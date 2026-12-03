//! PERC unified Zero-Residual-Leak Pool-Aggregate & Provisional Dual-[L_*, U^*] Dispute Escrow
//! SQLite WAL CAS Ledger with Single-Query Tear-Free Snapshots (`counter_1query_full`).
//!
//! Accounting identity (exact at every commit, zero dependence on hidden R_i):
//!   B_base(t) = funded
//!               - sum_{CLOSED|TIMEOUT} Q_j
//!               - sum_{DISPUTE_ESCROW} (L_{*,j} + dispute_locked_j)   [= sum_{DISPUTE_ESCROW} U^*_j]
//!               - sum_{ACTIVE} D_j
//!   C_pool(t) = sum_{ACTIVE j} C_{R,j}(t)                              (BabyJubJub Pedersen sum)
//!   S_spent(t)= max(0, -B_base(t))                                     (public active deficit draw)
//!   B_free(t) = B_base(t) + R_pool(t) >= 0   <=>   R_pool(t) >= S_spent(t)
//!
//! Single-Proof Zero-Residual-Leak Closes:
//! 1. `admit_zero_residual_fast_close` (ACTIVE -> CLOSED):
//!    - Requires `refund_wire == 0` and `dispute_gap == 0`.
//!    - Retires C_{R,i} from C_pool, immediately credits (D_i - Q_i) to B_base at t_cash.
//!    - Preserves B_free' = B_free + (D_i - Q_i - R_i) >= B_free >= 0 (even when s_spent > 0).
//!    - Emits ONLY (sid, Q_i, 0, tx_hash, pool_ver').
//! 2. `admit_provisional_dispute_close` (ACTIVE -> DISPUTE_ESCROW):
//!    - Requires `refund_wire == 0` and `dispute_gap = U^* - L_* > 0`, `L_* >= 0`, `U^* <= D_i`.
//!    - Retires C_{R,i} from C_pool, settles undisputed L_* immediately, locks `dispute_gap` in
//!      DISPUTE_ESCROW, and IMMEDIATELY credits (D_i - U^*) to B_base at t_cash.
//!    - Preserves B_free' = B_free + (D_i - U^* - R_i) >= B_free >= 0 (even when s_spent > 0!).
//!    - Emits ONLY (sid, L_*, dispute_gap, tx_hash, pool_ver').
//! 3. `resolve_dispute_escrow` (DISPUTE_ESCROW -> CLOSED):
//!    - Before grace deadline: verifies Ed25519-signed missing-slot resolution `Q_true in [L_*, U^*]`,
//!      credits (U^* - Q_true) to B_base at t_resolve, releases escrow lock.
//!    - After grace deadline (expiry): settles at worst-case U^* with 0 credit, 0 additional deficit,
//!      and 0 operator uncovered risk.

use crate::babyjub::{pedersen_commit_big, BjAffine};
use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use rusqlite::{params, Connection, OptionalExtension, TransactionBehavior};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::Path;
use std::time::Instant;

pub const DISPUTE_RESOLVE_DOMAIN: &str = "PERC_V6_DISPUTE_RESOLVE_V1";

pub fn dispute_resolution_message(
    sid: &str,
    lower_bound: i64,
    dispute_gap: i64,
    q_true: i64,
    opening_hash: &str,
) -> Vec<u8> {
    format!(
        "{}|{}|{}|{}|{}|{}",
        DISPUTE_RESOLVE_DOMAIN, sid, lower_bound, dispute_gap, q_true, opening_hash
    )
    .into_bytes()
}

pub fn sign_dispute_resolution(
    signing_key: &SigningKey,
    sid: &str,
    lower_bound: i64,
    dispute_gap: i64,
    q_true: i64,
    opening_hash: &str,
) -> String {
    let msg = dispute_resolution_message(sid, lower_bound, dispute_gap, q_true, opening_hash);
    let sig = signing_key.sign(&msg);
    hex::encode(sig.to_bytes())
}

pub fn verify_dispute_resolution_sig(
    pubkey_hex: &str,
    sid: &str,
    lower_bound: i64,
    dispute_gap: i64,
    q_true: i64,
    opening_hash: &str,
    sig_hex: &str,
) -> Result<(), String> {
    let pk_bytes = hex::decode(pubkey_hex)
        .map_err(|_| "invalid_resolution_signature: bad pubkey hex".to_string())?;
    let pk_arr: [u8; 32] = pk_bytes
        .try_into()
        .map_err(|_| "invalid_resolution_signature: pubkey must be 32 bytes".to_string())?;
    let vk = VerifyingKey::from_bytes(&pk_arr)
        .map_err(|_| "invalid_resolution_signature: invalid Ed25519 pubkey".to_string())?;

    let sig_bytes = hex::decode(sig_hex)
        .map_err(|_| "invalid_resolution_signature: bad signature hex".to_string())?;
    let sig_arr: [u8; 64] = sig_bytes
        .try_into()
        .map_err(|_| "invalid_resolution_signature: signature must be 64 bytes".to_string())?;
    let sig = Signature::from_bytes(&sig_arr);

    let msg = dispute_resolution_message(sid, lower_bound, dispute_gap, q_true, opening_hash);
    vk.verify(&msg, &sig)
        .map_err(|_| "invalid_resolution_signature: Ed25519 verify failed".to_string())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PoolAccountSnapshot {
    pub account: String,
    pub funded: i64,
    pub b_base: i64,
    pub s_spent: i64,
    pub dispute_locked_total: i64,
    pub pool_cx: String,
    pub pool_cy: String,
    pub pool_version: i64,
    pub spend_seq: i64,
    pub active_count: i64,
    pub dispute_escrow_count: i64,
    pub closed_count: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SessionSnapshot {
    pub sid: String,
    pub deposit: i64,
    pub state: String,
    pub revision: i64,
    pub comm_x: String,
    pub comm_y: String,
    pub phase: String,
    pub charged: i64,
    pub lower_bound: i64,
    pub dispute_locked: i64,
    pub dispute_pubkey_hex: String,
    pub grace_deadline_ts: i64,
    pub cash_ts: i64,
    pub resolve_ts: i64,
    pub resolution_mode: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ShortfallEnrollReceipt {
    pub sid: String,
    pub deposit: i64,
    pub sigma_proven: i64,
    pub pool_version: i64,
    pub spend_seq: i64,
    pub b_base_after: i64,
    pub s_spent_after: i64,
    pub event_ts: i64,
    pub wal_lock_hold_us: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PoolUpdateReceipt {
    pub sid: String,
    pub new_revision: i64,
    pub relation: String,
    pub pool_version: i64,
    pub pool_cx_after: String,
    pub pool_cy_after: String,
    pub event_ts: i64,
    pub wal_lock_hold_us: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZeroResidualFastCloseReceipt {
    pub sid: String,
    pub q_charge: i64,
    pub dispute_gap: i64,
    pub tx_hash: String,
    pub pool_version: i64,
    pub immediate_credit: i64,
    pub b_base_after: i64,
    pub s_spent_after: i64,
    pub dispute_locked_total_after: i64,
    pub pool_cx_after: String,
    pub pool_cy_after: String,
    pub t_cash: i64,
    pub wal_lock_hold_us: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProvisionalDisputeCloseReceipt {
    pub sid: String,
    pub lower_bound: i64,
    pub dispute_gap: i64,
    pub upper_bound: i64,
    pub tx_hash: String,
    pub pool_version: i64,
    pub immediate_credit: i64,
    pub b_base_after: i64,
    pub s_spent_after: i64,
    pub dispute_locked_after: i64,
    pub dispute_locked_total_after: i64,
    pub pool_cx_after: String,
    pub pool_cy_after: String,
    pub t_cash: i64,
    pub grace_deadline_ts: i64,
    pub wal_lock_hold_us: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DisputeResolutionReceipt {
    pub sid: String,
    pub mode: String,
    pub q_final: i64,
    pub lower_bound: i64,
    pub upper_bound: i64,
    pub unlocked_credit: i64,
    pub pool_version: i64,
    pub b_base_after: i64,
    pub s_spent_after: i64,
    pub dispute_locked_total_after: i64,
    pub t_resolve: i64,
    pub wal_lock_hold_us: f64,
}

pub struct UnifiedPoolLedger {
    conn: Connection,
}

impl UnifiedPoolLedger {
    pub fn open(db_path: &Path) -> Result<Self, String> {
        if let Some(parent) = db_path.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("mkdir: {}", e))?;
        }
        let conn = Connection::open(db_path).map_err(|e| format!("open sqlite: {}", e))?;
        conn.execute_batch(
            "
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = FULL;
            PRAGMA foreign_keys = ON;
            PRAGMA busy_timeout = 30000;

            CREATE TABLE IF NOT EXISTS accounts (
                account TEXT PRIMARY KEY,
                funded INTEGER NOT NULL,
                b_base INTEGER NOT NULL,
                s_spent INTEGER NOT NULL,
                dispute_locked_total INTEGER NOT NULL DEFAULT 0,
                pool_cx TEXT NOT NULL,
                pool_cy TEXT NOT NULL,
                pool_version INTEGER NOT NULL DEFAULT 0,
                spend_seq INTEGER NOT NULL DEFAULT 0,
                active_count INTEGER NOT NULL DEFAULT 0,
                dispute_escrow_count INTEGER NOT NULL DEFAULT 0,
                closed_count INTEGER NOT NULL DEFAULT 0,
                CHECK (funded >= 0),
                CHECK (s_spent >= 0),
                CHECK (dispute_locked_total >= 0),
                CHECK (active_count >= 0),
                CHECK (dispute_escrow_count >= 0),
                CHECK (closed_count >= 0),
                CHECK ((b_base >= 0 AND s_spent = 0) OR (b_base < 0 AND s_spent = -b_base))
            );

            CREATE TABLE IF NOT EXISTS sessions (
                sid TEXT PRIMARY KEY,
                account TEXT NOT NULL REFERENCES accounts(account),
                deposit INTEGER NOT NULL,
                state TEXT NOT NULL,
                revision INTEGER NOT NULL DEFAULT 0,
                comm_x TEXT NOT NULL,
                comm_y TEXT NOT NULL,
                phase TEXT NOT NULL DEFAULT 'ACTIVE',
                charged INTEGER NOT NULL DEFAULT 0,
                lower_bound INTEGER NOT NULL DEFAULT 0,
                dispute_locked INTEGER NOT NULL DEFAULT 0,
                dispute_pubkey_hex TEXT NOT NULL DEFAULT '',
                grace_deadline_ts INTEGER NOT NULL DEFAULT 0,
                cash_ts INTEGER NOT NULL DEFAULT 0,
                resolve_ts INTEGER NOT NULL DEFAULT 0,
                resolution_mode TEXT NOT NULL DEFAULT '',
                CHECK (deposit >= 0 AND charged >= 0 AND charged <= deposit),
                CHECK (lower_bound >= 0 AND dispute_locked >= 0 AND lower_bound + dispute_locked <= deposit),
                CHECK (phase IN ('ACTIVE', 'DISPUTE_ESCROW', 'CLOSED', 'TIMEOUT'))
            );

            CREATE TRIGGER IF NOT EXISTS session_count_insert AFTER INSERT ON sessions BEGIN
                UPDATE accounts
                SET active_count = active_count + (NEW.phase = 'ACTIVE'),
                    dispute_escrow_count = dispute_escrow_count + (NEW.phase = 'DISPUTE_ESCROW'),
                    closed_count = closed_count + (NEW.phase IN ('CLOSED', 'TIMEOUT'))
                WHERE account = NEW.account;
            END;

            CREATE TRIGGER IF NOT EXISTS session_count_delete AFTER DELETE ON sessions BEGIN
                UPDATE accounts
                SET active_count = active_count - (OLD.phase = 'ACTIVE'),
                    dispute_escrow_count = dispute_escrow_count - (OLD.phase = 'DISPUTE_ESCROW'),
                    closed_count = closed_count - (OLD.phase IN ('CLOSED', 'TIMEOUT'))
                WHERE account = OLD.account;
            END;

            CREATE TRIGGER IF NOT EXISTS session_count_move AFTER UPDATE OF phase, account ON sessions
            WHEN OLD.phase <> NEW.phase OR OLD.account <> NEW.account BEGIN
                UPDATE accounts
                SET active_count = active_count - (OLD.phase = 'ACTIVE'),
                    dispute_escrow_count = dispute_escrow_count - (OLD.phase = 'DISPUTE_ESCROW'),
                    closed_count = closed_count - (OLD.phase IN ('CLOSED', 'TIMEOUT'))
                WHERE account = OLD.account;
                UPDATE accounts
                SET active_count = active_count + (NEW.phase = 'ACTIVE'),
                    dispute_escrow_count = dispute_escrow_count + (NEW.phase = 'DISPUTE_ESCROW'),
                    closed_count = closed_count + (NEW.phase IN ('CLOSED', 'TIMEOUT'))
                WHERE account = NEW.account;
            END;

            CREATE TABLE IF NOT EXISTS tx_log (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                kind TEXT NOT NULL,
                sid TEXT NOT NULL,
                pool_version INTEGER NOT NULL,
                spend_seq INTEGER NOT NULL,
                event_ts INTEGER NOT NULL,
                public_summary_json TEXT NOT NULL
            );
            ",
        )
        .map_err(|e| format!("init unified schema: {}", e))?;
        Ok(Self { conn })
    }

    pub fn open_readonly(db_path: &Path) -> Result<Self, String> {
        let conn = Connection::open_with_flags(
            db_path,
            rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY | rusqlite::OpenFlags::SQLITE_OPEN_NO_MUTEX,
        )
        .map_err(|e| format!("open sqlite ro: {}", e))?;
        conn.busy_timeout(std::time::Duration::from_secs(30))
            .map_err(|e| format!("busy_timeout: {}", e))?;
        Ok(Self { conn })
    }

    pub fn fund(&mut self, account: &str, amount: i64) -> Result<PoolAccountSnapshot, String> {
        if amount <= 0 {
            return Err("fund amount must be positive".into());
        }
        let (id_x, id_y) = BjAffine::identity().to_dec_strings();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;
        let exists: Option<(i64, i64)> = tx
            .query_row(
                "SELECT funded, b_base FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?)),
            )
            .optional()
            .map_err(|e| format!("query acct: {}", e))?;
        if let Some((f, b)) = exists {
            let nb = b + amount;
            let ns = if nb < 0 { -nb } else { 0 };
            tx.execute(
                "UPDATE accounts SET funded = ?1, b_base = ?2, s_spent = ?3 WHERE account = ?4",
                params![f + amount, nb, ns, account],
            )
            .map_err(|e| format!("update fund: {}", e))?;
        } else {
            tx.execute(
                "INSERT INTO accounts (account, funded, b_base, s_spent, dispute_locked_total, pool_cx, pool_cy, pool_version, spend_seq, active_count, dispute_escrow_count, closed_count)
                 VALUES (?1, ?2, ?2, 0, 0, ?3, ?4, 0, 0, 0, 0, 0)",
                params![account, amount, id_x, id_y],
            )
            .map_err(|e| format!("insert fund: {}", e))?;
        }
        tx.commit().map_err(|e| format!("commit fund: {}", e))?;
        self.account_snapshot(account)
    }

    /// Base-solvent enrollment (`b_base >= deposit`): 0 shortfall proof, 0 bits leaked.
    pub fn enroll_base_solvent(
        &mut self,
        account: &str,
        sid: &str,
        deposit: i64,
        genesis_state: &str,
        dispute_pubkey_hex: &str,
        event_ts: i64,
    ) -> Result<PoolAccountSnapshot, String> {
        if deposit < 0 {
            return Err("invalid_deposit".into());
        }
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;
        let (b_base, pver, sseq): (i64, i64, i64) = tx
            .query_row(
                "SELECT b_base, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;
        if b_base < deposit {
            return Err(format!(
                "shortfall_required: b_base {} < deposit {} (need sigma={})",
                b_base,
                deposit,
                deposit - b_base
            ));
        }
        let nb = b_base - deposit;
        let ns = if nb < 0 { -nb } else { 0 };
        let (id_x, id_y) = BjAffine::identity().to_dec_strings();
        tx.execute(
            "UPDATE accounts SET b_base = ?1, s_spent = ?2, pool_version = pool_version + 1 WHERE account = ?3",
            params![nb, ns, account],
        )
        .map_err(|e| format!("update acct: {}", e))?;
        tx.execute(
            "INSERT INTO sessions (sid, account, deposit, state, revision, comm_x, comm_y, phase, charged, lower_bound, dispute_locked, dispute_pubkey_hex, grace_deadline_ts, cash_ts, resolve_ts, resolution_mode)
             VALUES (?1, ?2, ?3, ?4, 0, ?5, ?6, 'ACTIVE', 0, 0, 0, ?7, 0, 0, 0, '')",
            params![sid, account, deposit, genesis_state, id_x, id_y, dispute_pubkey_hex],
        )
        .map_err(|e| format!("insert session: {}", e))?;
        let summary = serde_json::json!({
            "sid": sid,
            "deposit": deposit,
            "mode": "base_solvent",
            "event_ts": event_ts,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('ENROLL_BASE', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, event_ts, summary],
        )
        .map_err(|e| format!("log: {}", e))?;
        tx.commit().map_err(|e| format!("commit: {}", e))?;
        self.account_snapshot(account)
    }

    /// Shortfall-gated arrival enrollment with strict `(pool_version, spend_seq)` CAS guard.
    /// Rejects stale concurrent arrivals atomically (`stale_pool_version`) leaving DB byte-identical.
    #[allow(clippy::too_many_arguments)]
    pub fn enroll_shortfall_arrival(
        &mut self,
        account: &str,
        sid: &str,
        deposit: i64,
        genesis_state: &str,
        dispute_pubkey_hex: &str,
        expected_pool_version: i64,
        expected_spend_seq: i64,
        proven_cpool_x: &str,
        proven_cpool_y: &str,
        proven_sigma: i64,
        proof_verified: bool,
        proof_sha256: &str,
        event_ts: i64,
    ) -> Result<ShortfallEnrollReceipt, String> {
        if !proof_verified {
            return Err("invalid_shortfall_proof".into());
        }
        if deposit < 0 {
            return Err("invalid_deposit".into());
        }
        let t0 = Instant::now();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;
        let (b_base, pool_cx, pool_cy, pver, sseq): (i64, String, String, i64, i64) = tx
            .query_row(
                "SELECT b_base, pool_cx, pool_cy, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        if pver != expected_pool_version || sseq != expected_spend_seq {
            return Err(format!(
                "stale_pool_version: expected (ver={}, spend_seq={}), live (ver={}, spend_seq={})",
                expected_pool_version, expected_spend_seq, pver, sseq
            ));
        }
        if proven_cpool_x != pool_cx || proven_cpool_y != pool_cy {
            return Err("cpool_commitment_mismatch".into());
        }

        let nb = b_base - deposit;
        let req_sigma = if nb < 0 { -nb } else { 0 };
        if proven_sigma < req_sigma {
            return Err(format!(
                "insufficient_shortfall_threshold: proven sigma {} < required cumulative deficit {}",
                proven_sigma, req_sigma
            ));
        }

        let updated = tx
            .execute(
                "UPDATE accounts
                 SET b_base = ?1, s_spent = ?2, pool_version = pool_version + 1, spend_seq = spend_seq + 1
                 WHERE account = ?3 AND pool_version = ?4 AND spend_seq = ?5",
                params![nb, req_sigma, account, expected_pool_version, expected_spend_seq],
            )
            .map_err(|e| format!("cas update acct: {}", e))?;
        if updated != 1 {
            return Err("stale_pool_version: CAS rowcount != 1".into());
        }

        let (id_x, id_y) = BjAffine::identity().to_dec_strings();
        tx.execute(
            "INSERT INTO sessions (sid, account, deposit, state, revision, comm_x, comm_y, phase, charged, lower_bound, dispute_locked, dispute_pubkey_hex, grace_deadline_ts, cash_ts, resolve_ts, resolution_mode)
             VALUES (?1, ?2, ?3, ?4, 0, ?5, ?6, 'ACTIVE', 0, 0, 0, ?7, 0, 0, 0, '')",
            params![sid, account, deposit, genesis_state, id_x, id_y, dispute_pubkey_hex],
        )
        .map_err(|e| format!("insert session: {}", e))?;

        let summary = serde_json::json!({
            "sid": sid,
            "deposit": deposit,
            "sigma_proven": proven_sigma,
            "proof_sha256": proof_sha256,
            "mode": "shortfall_gated",
            "event_ts": event_ts,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('ENROLL_SHORTFALL', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq + 1, event_ts, summary],
        )
        .map_err(|e| format!("log: {}", e))?;

        tx.commit().map_err(|e| format!("commit: {}", e))?;
        let wal_lock_hold_us = t0.elapsed().as_secs_f64() * 1e6;

        Ok(ShortfallEnrollReceipt {
            sid: sid.to_string(),
            deposit,
            sigma_proven: proven_sigma,
            pool_version: pver + 1,
            spend_seq: sseq + 1,
            b_base_after: nb,
            s_spent_after: req_sigma,
            event_ts,
            wal_lock_hold_us,
        })
    }

    /// Unified Poseidon(11) Tier-1 or Tier-2 Pedersen Pool-Update (supports deltaR == 0 cover frames & deltaR > 0).
    /// Homomorphically updates `C_{R,i} <- C_{R,i} + C_delta` and `C_pool <- C_pool + C_delta`.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_pool_update(
        &mut self,
        sid: &str,
        expected_rev: i64,
        expected_state: &str,
        next_state: &str,
        c_delta_x: &str,
        c_delta_y: &str,
        relation: &str,
        proof_verified: bool,
        proof_sha256: &str,
        event_ts: i64,
    ) -> Result<PoolUpdateReceipt, String> {
        if !proof_verified {
            return Err("invalid_pool_update_proof".into());
        }
        let delta_pt = BjAffine::from_dec_strings(c_delta_x, c_delta_y)?;
        let t0 = Instant::now();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;

        let (account, cur_state, cur_rev, comm_x, comm_y, phase): (
            String,
            String,
            i64,
            String,
            String,
            String,
        ) = tx
            .query_row(
                "SELECT account, state, revision, comm_x, comm_y, phase FROM sessions WHERE sid = ?1",
                params![sid],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?)),
            )
            .map_err(|e| format!("unknown session {}: {}", sid, e))?;

        if phase != "ACTIVE" || cur_rev != expected_rev || cur_state != expected_state {
            return Err("stale_session_cas: revision, predecessor state, or phase mismatch".into());
        }

        let (pool_cx, pool_cy, pver, sseq): (String, String, i64, i64) = tx
            .query_row(
                "SELECT pool_cx, pool_cy, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        let sess_c = BjAffine::from_dec_strings(&comm_x, &comm_y)?;
        let pool_c = BjAffine::from_dec_strings(&pool_cx, &pool_cy)?;
        let new_sess_c = sess_c.to_extended().add(&delta_pt.to_extended()).to_affine();
        let new_pool_c = pool_c.to_extended().add(&delta_pt.to_extended()).to_affine();
        let (nsx, nsy) = new_sess_c.to_dec_strings();
        let (npx, npy) = new_pool_c.to_dec_strings();

        let cas = tx
            .execute(
                "UPDATE sessions SET state = ?1, revision = revision + 1, comm_x = ?2, comm_y = ?3
                 WHERE sid = ?4 AND revision = ?5 AND state = ?6 AND phase = 'ACTIVE'",
                params![next_state, nsx, nsy, sid, expected_rev, expected_state],
            )
            .map_err(|e| format!("cas update session: {}", e))?;
        if cas != 1 {
            return Err("stale_session_cas".into());
        }

        tx.execute(
            "UPDATE accounts SET pool_cx = ?1, pool_cy = ?2, pool_version = pool_version + 1 WHERE account = ?3",
            params![npx, npy, account],
        )
        .map_err(|e| format!("update pool_c: {}", e))?;

        let summary = serde_json::json!({
            "sid": sid,
            "new_revision": expected_rev + 1,
            "relation": relation,
            "c_delta_x": c_delta_x,
            "c_delta_y": c_delta_y,
            "proof_sha256": proof_sha256,
            "event_ts": event_ts,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('POOL_UPDATE', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, event_ts, summary],
        )
        .map_err(|e| format!("log: {}", e))?;

        tx.commit().map_err(|e| format!("commit: {}", e))?;
        let wal_lock_hold_us = t0.elapsed().as_secs_f64() * 1e6;

        Ok(PoolUpdateReceipt {
            sid: sid.to_string(),
            new_revision: expected_rev + 1,
            relation: relation.to_string(),
            pool_version: pver + 1,
            pool_cx_after: npx,
            pool_cy_after: npy,
            event_ts,
            wal_lock_hold_us,
        })
    }

    /// Single-Proof Zero-Residual-Leak Exact Fast-Close (`ACTIVE -> CLOSED`):
    /// - Enforces `refund_wire == 0` AND `dispute_gap == 0`.
    /// - Retires `C_{R,i}` from `C_pool`, immediately credits `(D_i - Q_i)` to `b_base` at `t_cash`.
    /// - Preserves `B_free' = B_free + (D_i - Q_i - R_i) >= B_free >= 0` even when `s_spent > 0`.
    /// - Emits ONLY `(sid, Q_i, 0, tx_hash, pool_ver')`.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_zero_residual_fast_close(
        &mut self,
        sid: &str,
        expected_rev: i64,
        expected_state: &str,
        terminal_state: &str,
        q_charge: i64,
        refund_wire: i64,
        dispute_gap: i64,
        proof_verified: bool,
        tx_hash: &str,
        t_cash: i64,
    ) -> Result<ZeroResidualFastCloseReceipt, String> {
        if !proof_verified {
            return Err("invalid_fast_close_proof".into());
        }
        if refund_wire != 0 {
            return Err(format!(
                "residual_leak_rejected: Zero-Residual-Leak Fast-Close forbids non-zero refund_wire (got {})",
                refund_wire
            ));
        }
        if dispute_gap != 0 {
            return Err(format!(
                "nonzero_dispute_gap_for_fast_close: fast close requires dispute_gap == 0 (got {})",
                dispute_gap
            ));
        }

        let t0 = Instant::now();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;

        let (account, deposit, cur_state, cur_rev, comm_x, comm_y, phase): (
            String,
            i64,
            String,
            i64,
            String,
            String,
            String,
        ) = tx
            .query_row(
                "SELECT account, deposit, state, revision, comm_x, comm_y, phase FROM sessions WHERE sid = ?1",
                params![sid],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?, r.get(6)?)),
            )
            .map_err(|e| format!("unknown session {}: {}", sid, e))?;

        if phase != "ACTIVE" || cur_rev != expected_rev || cur_state != expected_state {
            return Err("stale_session_cas_on_close".into());
        }
        if q_charge < 0 || q_charge > deposit {
            return Err("invalid_terminal_charge".into());
        }

        let (b_base, dispute_locked_total, pool_cx, pool_cy, pver, sseq): (
            i64,
            i64,
            String,
            String,
            i64,
            i64,
        ) = tx
            .query_row(
                "SELECT b_base, dispute_locked_total, pool_cx, pool_cy, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        let sess_c = BjAffine::from_dec_strings(&comm_x, &comm_y)?;
        let pool_c = BjAffine::from_dec_strings(&pool_cx, &pool_cy)?;
        let new_pool_c = pool_c.to_extended().sub(&sess_c.to_extended()).to_affine();
        let (npx, npy) = new_pool_c.to_dec_strings();
        let (id_x, id_y) = BjAffine::identity().to_dec_strings();

        let immediate_credit = deposit - q_charge;
        let new_b_base = b_base + immediate_credit;
        let new_s_spent = if new_b_base < 0 { -new_b_base } else { 0 };

        let cas = tx
            .execute(
                "UPDATE sessions
                 SET state = ?1, revision = revision + 1, comm_x = ?2, comm_y = ?3,
                     phase = 'CLOSED', charged = ?4, lower_bound = ?4, dispute_locked = 0,
                     cash_ts = ?5, resolve_ts = ?5, resolution_mode = 'EXACT_IMMEDIATE'
                 WHERE sid = ?6 AND revision = ?7 AND state = ?8 AND phase = 'ACTIVE'",
                params![
                    terminal_state,
                    id_x,
                    id_y,
                    q_charge,
                    t_cash,
                    sid,
                    expected_rev,
                    expected_state
                ],
            )
            .map_err(|e| format!("cas fast close session: {}", e))?;
        if cas != 1 {
            return Err("stale_session_cas_on_close".into());
        }

        tx.execute(
            "UPDATE accounts
             SET b_base = ?1, s_spent = ?2, pool_cx = ?3, pool_cy = ?4, pool_version = pool_version + 1
             WHERE account = ?5",
            params![new_b_base, new_s_spent, npx, npy, account],
        )
        .map_err(|e| format!("update acct fast close: {}", e))?;

        // Public transcript emits ONLY (sid, Q_i, 0, tx_hash, pool_ver')!
        let summary = serde_json::json!({
            "sid": sid,
            "Q_i": q_charge,
            "dispute_gap": 0,
            "tx_hash": tx_hash,
            "pool_version": pver + 1,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('ZERO_RESIDUAL_FAST_CLOSE', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, t_cash, summary],
        )
        .map_err(|e| format!("log fast close: {}", e))?;

        tx.commit().map_err(|e| format!("commit fast close: {}", e))?;
        let wal_lock_hold_us = t0.elapsed().as_secs_f64() * 1e6;

        Ok(ZeroResidualFastCloseReceipt {
            sid: sid.to_string(),
            q_charge,
            dispute_gap: 0,
            tx_hash: tx_hash.to_string(),
            pool_version: pver + 1,
            immediate_credit,
            b_base_after: new_b_base,
            s_spent_after: new_s_spent,
            dispute_locked_total_after: dispute_locked_total,
            pool_cx_after: npx,
            pool_cy_after: npy,
            t_cash,
            wal_lock_hold_us,
        })
    }

    /// Single-Proof Zero-Residual-Leak Provisional Dual-[L_*, U^*] Dispute Close (`ACTIVE -> DISPUTE_ESCROW`):
    /// - Enforces `refund_wire == 0`, `dispute_gap = U^* - L_* > 0`, `L_* >= 0`, `U^* <= D_i`.
    /// - Retires `C_{R,i}` from `C_pool`.
    /// - Settles undisputed `L_*` immediately, records `dispute_locked = dispute_gap` in `DISPUTE_ESCROW`.
    /// - IMMEDIATELY credits `(D_i - U^*)` to `b_base` at `t_cash`, preserving `B_free' >= B_free >= 0`
    ///   even when `s_spent > 0`!
    /// - Emits ONLY `(sid, L_*, dispute_gap, tx_hash, pool_ver')`.
    #[allow(clippy::too_many_arguments)]
    pub fn admit_provisional_dispute_close(
        &mut self,
        sid: &str,
        expected_rev: i64,
        expected_state: &str,
        terminal_state: &str,
        lower_bound: i64,
        dispute_gap: i64,
        refund_wire: i64,
        proof_verified: bool,
        tx_hash: &str,
        t_cash: i64,
        grace_deadline_ts: i64,
    ) -> Result<ProvisionalDisputeCloseReceipt, String> {
        if !proof_verified {
            return Err("invalid_dispute_close_proof".into());
        }
        if refund_wire != 0 {
            return Err(format!(
                "residual_leak_rejected: Provisional Dispute Close forbids non-zero refund_wire (got {})",
                refund_wire
            ));
        }
        if dispute_gap <= 0 {
            return Err(format!(
                "invalid_dispute_gap: provisional dispute close requires dispute_gap > 0 (got {})",
                dispute_gap
            ));
        }
        if lower_bound < 0 {
            return Err(format!(
                "invalid_dispute_bounds: negative lower_bound {}",
                lower_bound
            ));
        }
        let upper_bound = lower_bound
            .checked_add(dispute_gap)
            .ok_or_else(|| "invalid_dispute_bounds: upper_bound overflow".to_string())?;
        if grace_deadline_ts < t_cash {
            return Err("invalid_grace_deadline: deadline precedes t_cash".into());
        }

        let t0 = Instant::now();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;

        let (account, deposit, cur_state, cur_rev, comm_x, comm_y, phase): (
            String,
            i64,
            String,
            i64,
            String,
            String,
            String,
        ) = tx
            .query_row(
                "SELECT account, deposit, state, revision, comm_x, comm_y, phase FROM sessions WHERE sid = ?1",
                params![sid],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?, r.get(6)?)),
            )
            .map_err(|e| format!("unknown session {}: {}", sid, e))?;

        if phase != "ACTIVE" || cur_rev != expected_rev || cur_state != expected_state {
            return Err("stale_session_cas_on_dispute_close".into());
        }
        if upper_bound > deposit {
            return Err(format!(
                "invalid_dispute_bounds: U*={} (L*={} + gap={}) exceeds deposit {}",
                upper_bound, lower_bound, dispute_gap, deposit
            ));
        }

        let (b_base, dispute_locked_total, pool_cx, pool_cy, pver, sseq): (
            i64,
            i64,
            String,
            String,
            i64,
            i64,
        ) = tx
            .query_row(
                "SELECT b_base, dispute_locked_total, pool_cx, pool_cy, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        // Homomorphically retire vehicle i's active commitment C_{R,i} from C_pool!
        let sess_c = BjAffine::from_dec_strings(&comm_x, &comm_y)?;
        let pool_c = BjAffine::from_dec_strings(&pool_cx, &pool_cy)?;
        let new_pool_c = pool_c.to_extended().sub(&sess_c.to_extended()).to_affine();
        let (npx, npy) = new_pool_c.to_dec_strings();
        let (id_x, id_y) = BjAffine::identity().to_dec_strings();

        // Credit D_i - U^* immediately at t_cash!
        // Since circuit enforces R_i <= D_i - U^*, B_free' = B_free + (D_i - U^* - R_i) >= B_free >= 0.
        let immediate_credit = deposit - upper_bound;
        let new_b_base = b_base + immediate_credit;
        let new_s_spent = if new_b_base < 0 { -new_b_base } else { 0 };
        let new_dispute_locked_total = dispute_locked_total + dispute_gap;

        let cas = tx
            .execute(
                "UPDATE sessions
                 SET state = ?1, revision = revision + 1, comm_x = ?2, comm_y = ?3,
                     phase = 'DISPUTE_ESCROW', charged = ?4, lower_bound = ?4, dispute_locked = ?5,
                     grace_deadline_ts = ?6, cash_ts = ?7, resolve_ts = 0, resolution_mode = 'ESCROW_PENDING'
                 WHERE sid = ?8 AND revision = ?9 AND state = ?10 AND phase = 'ACTIVE'",
                params![
                    terminal_state,
                    id_x,
                    id_y,
                    lower_bound,
                    dispute_gap,
                    grace_deadline_ts,
                    t_cash,
                    sid,
                    expected_rev,
                    expected_state
                ],
            )
            .map_err(|e| format!("cas dispute close session: {}", e))?;
        if cas != 1 {
            return Err("stale_session_cas_on_dispute_close".into());
        }

        tx.execute(
            "UPDATE accounts
             SET b_base = ?1, s_spent = ?2, dispute_locked_total = ?3,
                 pool_cx = ?4, pool_cy = ?5, pool_version = pool_version + 1
             WHERE account = ?6",
            params![
                new_b_base,
                new_s_spent,
                new_dispute_locked_total,
                npx,
                npy,
                account
            ],
        )
        .map_err(|e| format!("update acct dispute close: {}", e))?;

        // Public transcript emits ONLY (sid, L_*, dispute_gap, tx_hash, pool_ver')!
        let summary = serde_json::json!({
            "sid": sid,
            "L_star": lower_bound,
            "dispute_gap": dispute_gap,
            "tx_hash": tx_hash,
            "pool_version": pver + 1,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('PROVISIONAL_DISPUTE_CLOSE', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, t_cash, summary],
        )
        .map_err(|e| format!("log dispute close: {}", e))?;

        tx.commit().map_err(|e| format!("commit dispute close: {}", e))?;
        let wal_lock_hold_us = t0.elapsed().as_secs_f64() * 1e6;

        Ok(ProvisionalDisputeCloseReceipt {
            sid: sid.to_string(),
            lower_bound,
            dispute_gap,
            upper_bound,
            tx_hash: tx_hash.to_string(),
            pool_version: pver + 1,
            immediate_credit,
            b_base_after: new_b_base,
            s_spent_after: new_s_spent,
            dispute_locked_after: dispute_gap,
            dispute_locked_total_after: new_dispute_locked_total,
            pool_cx_after: npx,
            pool_cy_after: npy,
            t_cash,
            grace_deadline_ts,
            wal_lock_hold_us,
        })
    }

    /// Resolve a `DISPUTE_ESCROW` session (`DISPUTE_ESCROW -> CLOSED`):
    /// - If `q_true = Some(q)`: verifies Ed25519-signed missing-slot resolution `q in [L_*, U^*]`
    ///   before `grace_deadline_ts`, credits `(U^* - q)` to `b_base` at `now_ts` (`t_resolve`).
    /// - If `q_true = None`: expires escrow after `grace_deadline_ts`, settling at `U^*` with
    ///   `0` credit, `0` operator uncovered risk, and `0` additional deficit.
    pub fn resolve_dispute_escrow(
        &mut self,
        sid: &str,
        q_true: Option<i64>,
        opening_hash: Option<&str>,
        sig_hex: Option<&str>,
        now_ts: i64,
    ) -> Result<DisputeResolutionReceipt, String> {
        let t0 = Instant::now();
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;

        let (account, phase, lower_bound, dispute_locked, pubkey_hex, grace_deadline_ts): (
            String,
            String,
            i64,
            i64,
            String,
            i64,
        ) = tx
            .query_row(
                "SELECT account, phase, lower_bound, dispute_locked, dispute_pubkey_hex, grace_deadline_ts
                 FROM sessions WHERE sid = ?1",
                params![sid],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?, r.get(5)?)),
            )
            .map_err(|e| format!("unknown session {}: {}", sid, e))?;

        if phase != "DISPUTE_ESCROW" {
            return Err(format!(
                "session_not_in_dispute_escrow: session {} is in phase {}",
                sid, phase
            ));
        }
        let upper_bound = lower_bound + dispute_locked;

        let (q_final, unlock_credit, mode): (i64, i64, &'static str) = match q_true {
            Some(q) => {
                if now_ts > grace_deadline_ts {
                    return Err(format!(
                        "dispute_grace_expired: now_ts {} > grace_deadline_ts {}",
                        now_ts, grace_deadline_ts
                    ));
                }
                if q < lower_bound || q > upper_bound {
                    return Err(format!(
                        "out_of_range_resolution: q_true {} not in [L*={}, U*={}]",
                        q, lower_bound, upper_bound
                    ));
                }
                let oh = opening_hash.ok_or_else(|| {
                    "invalid_resolution_signature: missing opening_hash".to_string()
                })?;
                let sh = sig_hex.ok_or_else(|| {
                    "invalid_resolution_signature: missing sig_hex".to_string()
                })?;
                verify_dispute_resolution_sig(
                    &pubkey_hex,
                    sid,
                    lower_bound,
                    dispute_locked,
                    q,
                    oh,
                    sh,
                )?;
                (q, upper_bound - q, "RESOLVED")
            }
            None => {
                if now_ts <= grace_deadline_ts {
                    return Err(format!(
                        "dispute_grace_not_expired: now_ts {} <= grace_deadline_ts {}",
                        now_ts, grace_deadline_ts
                    ));
                }
                (upper_bound, 0, "EXPIRED")
            }
        };

        let (b_base, dispute_locked_total, pver, sseq): (i64, i64, i64, i64) = tx
            .query_row(
                "SELECT b_base, dispute_locked_total, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        if dispute_locked_total < dispute_locked {
            return Err("invariant_error: dispute_locked_total < session dispute_locked".into());
        }

        let new_b_base = b_base + unlock_credit;
        let new_s_spent = if new_b_base < 0 { -new_b_base } else { 0 };
        let new_dispute_locked_total = dispute_locked_total - dispute_locked;

        let cas = tx
            .execute(
                "UPDATE sessions
                 SET phase = 'CLOSED', charged = ?1, dispute_locked = 0,
                     resolve_ts = ?2, resolution_mode = ?3
                 WHERE sid = ?4 AND phase = 'DISPUTE_ESCROW'",
                params![q_final, now_ts, mode, sid],
            )
            .map_err(|e| format!("cas resolve session: {}", e))?;
        if cas != 1 {
            return Err("session_not_in_dispute_escrow: CAS rowcount != 1".into());
        }

        tx.execute(
            "UPDATE accounts
             SET b_base = ?1, s_spent = ?2, dispute_locked_total = ?3, pool_version = pool_version + 1
             WHERE account = ?4",
            params![new_b_base, new_s_spent, new_dispute_locked_total, account],
        )
        .map_err(|e| format!("update acct resolve: {}", e))?;

        let summary = serde_json::json!({
            "sid": sid,
            "mode": mode,
            "Q_final": q_final,
            "unlocked_credit": unlock_credit,
            "opening_hash": opening_hash,
            "pool_version": pver + 1,
            "t_resolve": now_ts,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('RESOLVE_DISPUTE_ESCROW', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, now_ts, summary],
        )
        .map_err(|e| format!("log resolve: {}", e))?;

        tx.commit().map_err(|e| format!("commit resolve: {}", e))?;
        let wal_lock_hold_us = t0.elapsed().as_secs_f64() * 1e6;

        Ok(DisputeResolutionReceipt {
            sid: sid.to_string(),
            mode: mode.to_string(),
            q_final,
            lower_bound,
            upper_bound,
            unlocked_credit: unlock_credit,
            pool_version: pver + 1,
            b_base_after: new_b_base,
            s_spent_after: new_s_spent,
            dispute_locked_total_after: new_dispute_locked_total,
            t_resolve: now_ts,
            wal_lock_hold_us,
        })
    }

    /// Abnormal timeout settlement for an ACTIVE session (`ACTIVE -> TIMEOUT`):
    /// Payer opens timed-out session's `C_{R,i} = R_i*G + r_i*H` so Charger charges `D_i - R_i`
    /// and retires `C_{R,i}` with 0 overdraft.
    pub fn timeout_open_session(
        &mut self,
        sid: &str,
        revealed_r_i: u64,
        revealed_blinding_dec: &str,
        event_ts: i64,
    ) -> Result<PoolAccountSnapshot, String> {
        let blinding = num_bigint::BigUint::parse_bytes(revealed_blinding_dec.as_bytes(), 10)
            .ok_or_else(|| "invalid blinding scalar".to_string())?;
        let g = BjAffine::base8();
        let h = BjAffine::pedersen_h();
        let recomputed = pedersen_commit_big(&g, &h, revealed_r_i, &blinding);

        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)
            .map_err(|e| format!("tx: {}", e))?;

        let (account, deposit, comm_x, comm_y, phase): (String, i64, String, String, String) = tx
            .query_row(
                "SELECT account, deposit, comm_x, comm_y, phase FROM sessions WHERE sid = ?1",
                params![sid],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
            )
            .map_err(|e| format!("query session: {}", e))?;
        if phase != "ACTIVE" {
            return Err("session not active".into());
        }
        let sess_c = BjAffine::from_dec_strings(&comm_x, &comm_y)?;
        if recomputed != sess_c {
            return Err("timeout opening does not match session C_{R,i}".into());
        }
        let r_i = revealed_r_i as i64;
        if r_i > deposit {
            return Err("revealed R_i > deposit".into());
        }
        let q_to = deposit - r_i;

        let (b_base, pool_cx, pool_cy, pver, sseq): (i64, String, String, i64, i64) = tx
            .query_row(
                "SELECT b_base, pool_cx, pool_cy, pool_version, spend_seq FROM accounts WHERE account = ?1",
                params![account],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?, r.get(4)?)),
            )
            .map_err(|e| format!("query acct: {}", e))?;

        let pool_c = BjAffine::from_dec_strings(&pool_cx, &pool_cy)?;
        let new_pool_c = pool_c.to_extended().sub(&sess_c.to_extended()).to_affine();
        let (npx, npy) = new_pool_c.to_dec_strings();
        let (id_x, id_y) = BjAffine::identity().to_dec_strings();
        let new_b_base = b_base + (deposit - q_to); // = b_base + r_i
        let new_s_spent = if new_b_base < 0 { -new_b_base } else { 0 };

        tx.execute(
            "UPDATE sessions
             SET phase = 'TIMEOUT', charged = ?1, comm_x = ?2, comm_y = ?3,
                 resolve_ts = ?4, resolution_mode = 'TIMEOUT_OPEN'
             WHERE sid = ?5 AND phase = 'ACTIVE'",
            params![q_to, id_x, id_y, event_ts, sid],
        )
        .map_err(|e| format!("timeout session: {}", e))?;
        tx.execute(
            "UPDATE accounts
             SET b_base = ?1, s_spent = ?2, pool_cx = ?3, pool_cy = ?4, pool_version = pool_version + 1
             WHERE account = ?5",
            params![new_b_base, new_s_spent, npx, npy, account],
        )
        .map_err(|e| format!("timeout acct: {}", e))?;
        let summary = serde_json::json!({
            "sid": sid,
            "Q_timeout": q_to,
            "mode": "timeout_opening",
            "event_ts": event_ts,
        })
        .to_string();
        tx.execute(
            "INSERT INTO tx_log (kind, sid, pool_version, spend_seq, event_ts, public_summary_json)
             VALUES ('TIMEOUT_OPEN', ?1, ?2, ?3, ?4, ?5)",
            params![sid, pver + 1, sseq, event_ts, summary],
        )
        .map_err(|e| format!("log: {}", e))?;
        tx.commit().map_err(|e| format!("commit: {}", e))?;
        self.account_snapshot(&account)
    }

    /// Single-query tear-free `counter_1query_full` account snapshot.
    /// Reads all balances, pool commitment, version/seq, and trigger-maintained session phase
    /// counts in ONE atomic SQLite WAL SELECT (0 cross-query skew under concurrent writers).
    pub fn account_snapshot(&self, account: &str) -> Result<PoolAccountSnapshot, String> {
        self.conn
            .query_row(
                "SELECT funded, b_base, s_spent, dispute_locked_total, pool_cx, pool_cy,
                        pool_version, spend_seq, active_count, dispute_escrow_count, closed_count
                 FROM accounts WHERE account = ?1",
                params![account],
                |r| {
                    Ok(PoolAccountSnapshot {
                        account: account.to_string(),
                        funded: r.get(0)?,
                        b_base: r.get(1)?,
                        s_spent: r.get(2)?,
                        dispute_locked_total: r.get(3)?,
                        pool_cx: r.get(4)?,
                        pool_cy: r.get(5)?,
                        pool_version: r.get(6)?,
                        spend_seq: r.get(7)?,
                        active_count: r.get(8)?,
                        dispute_escrow_count: r.get(9)?,
                        closed_count: r.get(10)?,
                    })
                },
            )
            .map_err(|e| format!("acct snap 1q: {}", e))
    }

    pub fn session_snapshot(&self, sid: &str) -> Result<SessionSnapshot, String> {
        self.conn
            .query_row(
                "SELECT sid, deposit, state, revision, comm_x, comm_y, phase, charged,
                        lower_bound, dispute_locked, dispute_pubkey_hex, grace_deadline_ts,
                        cash_ts, resolve_ts, resolution_mode
                 FROM sessions WHERE sid = ?1",
                params![sid],
                |r| {
                    Ok(SessionSnapshot {
                        sid: r.get(0)?,
                        deposit: r.get(1)?,
                        state: r.get(2)?,
                        revision: r.get(3)?,
                        comm_x: r.get(4)?,
                        comm_y: r.get(5)?,
                        phase: r.get(6)?,
                        charged: r.get(7)?,
                        lower_bound: r.get(8)?,
                        dispute_locked: r.get(9)?,
                        dispute_pubkey_hex: r.get(10)?,
                        grace_deadline_ts: r.get(11)?,
                        cash_ts: r.get(12)?,
                        resolve_ts: r.get(13)?,
                        resolution_mode: r.get(14)?,
                    })
                },
            )
            .map_err(|e| format!("session snap {}: {}", sid, e))
    }

    /// Deterministic canonical SHA-256 digest of the entire SQLite ledger state (proves byte-identical
    /// state across rejected transactions).
    pub fn canonical_state_sha256(&self, account: &str) -> Result<String, String> {
        let acct = self.account_snapshot(account)?;
        let mut stmt = self
            .conn
            .prepare(
                "SELECT sid, deposit, state, revision, comm_x, comm_y, phase, charged,
                        lower_bound, dispute_locked, dispute_pubkey_hex, grace_deadline_ts,
                        cash_ts, resolve_ts, resolution_mode
                 FROM sessions WHERE account = ?1 ORDER BY sid",
            )
            .map_err(|e| format!("prep sessions: {}", e))?;
        let sessions: Vec<SessionSnapshot> = stmt
            .query_map(params![account], |r| {
                Ok(SessionSnapshot {
                    sid: r.get(0)?,
                    deposit: r.get(1)?,
                    state: r.get(2)?,
                    revision: r.get(3)?,
                    comm_x: r.get(4)?,
                    comm_y: r.get(5)?,
                    phase: r.get(6)?,
                    charged: r.get(7)?,
                    lower_bound: r.get(8)?,
                    dispute_locked: r.get(9)?,
                    dispute_pubkey_hex: r.get(10)?,
                    grace_deadline_ts: r.get(11)?,
                    cash_ts: r.get(12)?,
                    resolve_ts: r.get(13)?,
                    resolution_mode: r.get(14)?,
                })
            })
            .map_err(|e| format!("query sessions: {}", e))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("collect sessions: {}", e))?;

        let tx_count: i64 = self
            .conn
            .query_row("SELECT COUNT(*) FROM tx_log", [], |r| r.get(0))
            .map_err(|e| format!("count tx_log: {}", e))?;

        let blob = serde_json::json!({
            "account": acct,
            "sessions": sessions,
            "tx_log_count": tx_count,
        });
        let bytes = serde_json::to_vec(&blob).unwrap();
        let mut h = Sha256::new();
        h.update(&bytes);
        Ok(hex::encode(h.finalize()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::thread;

    fn tmp_db(tag: &str) -> (std::path::PathBuf, std::path::PathBuf) {
        let dir = std::env::temp_dir().join(format!(
            "perc_pool_ledger_{}_{}",
            tag,
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let db = dir.join("unified.sqlite");
        (dir, db)
    }

    fn test_signing_key(seed_byte: u8) -> (SigningKey, String) {
        let sk = SigningKey::from_bytes(&[seed_byte; 32]);
        let pk_hex = hex::encode(sk.verifying_key().to_bytes());
        (sk, pk_hex)
    }

    #[test]
    fn test_fast_close_and_provisional_dispute_escrow_solvency_with_positive_s_spent() {
        let (dir, db) = tmp_db("solvency");
        let mut ledger = UnifiedPoolLedger::open(&db).unwrap();
        let (_sk1, pk1) = test_signing_key(0x11);
        let (sk2, pk2) = test_signing_key(0x22);
        let (_sk3, pk3) = test_signing_key(0x33);

        // B_0 = 300,000; 3 base vehicles with D = 100,000 -> B_base = 0
        ledger.fund("fleet", 300_000).unwrap();
        ledger.enroll_base_solvent("fleet", "v1", 100_000, "g1", &pk1, 100).unwrap();
        ledger.enroll_base_solvent("fleet", "v2", 100_000, "g2", &pk2, 101).unwrap();
        ledger.enroll_base_solvent("fleet", "v3", 100_000, "g3", &pk3, 102).unwrap();

        let g = BjAffine::base8();
        let h = BjAffine::pedersen_h();
        let r1 = BigUint::from(11111u64);
        let r2 = BigUint::from(22222u64);
        let r3 = BigUint::from(33333u64);
        // R_1 = 60,000 (Q_1=30,000 <= D-R_1=40,000)
        // R_2 = 40,000 (L*=15,000, U*=45,000, gap=30,000; D-U*=55,000 >= R_2=40,000!)
        // R_3 = 90,000 -> R_pool = 190,000
        let (c1x, c1y) = pedersen_commit_big(&g, &h, 60_000, &r1).to_dec_strings();
        let (c2x, c2y) = pedersen_commit_big(&g, &h, 40_000, &r2).to_dec_strings();
        let (c3x, c3y) = pedersen_commit_big(&g, &h, 90_000, &r3).to_dec_strings();

        ledger.admit_pool_update("v1", 0, "g1", "s1_1", &c1x, &c1y, "rome_pool_tier1_update_unified", true, "p1", 200).unwrap();
        ledger.admit_pool_update("v2", 0, "g2", "s2_1", &c2x, &c2y, "rome_pool_tier2_update_unified", true, "p2", 201).unwrap();
        let u3 = ledger.admit_pool_update("v3", 0, "g3", "s3_1", &c3x, &c3y, "rome_pool_tier1_update_unified", true, "p3", 202).unwrap();

        // Shortfall arrival a0 draws 100,000 -> B_base = -100,000, S_spent = 100,000 <= R_pool (190,000)
        // B_free = -100,000 + 190,000 = +90,000
        let a0 = ledger
            .enroll_shortfall_arrival("fleet", "a0", 100_000, "ga0", &pk1, u3.pool_version, 0, &u3.pool_cx_after, &u3.pool_cy_after, 100_000, true, "pa0", 300)
            .unwrap();
        assert_eq!(a0.b_base_after, -100_000);
        assert_eq!(a0.s_spent_after, 100_000);

        // 1. Provisional Dispute Close on Veh2 while S_spent = 100,000 > 0!
        //    L* = 15,000, dispute_gap = 30,000 => U* = 45,000; immediate credit = D - U* = 55,000 at t_cash = 400.
        //    B_base' = -100,000 + 55,000 = -45,000 (S_spent' = 45,000 STILL POSITIVE!)
        //    R_pool' = 190,000 - 40,000 = 150,000 >= 45,000!
        //    B_free' = -45,000 + 150,000 = +105,000 = B_free(90,000) + (D - U* - R_2 = 15,000) >= B_free >= 0!
        let dc = ledger
            .admit_provisional_dispute_close("v2", 1, "s2_1", "term2", 15_000, 30_000, 0, true, "tx_dc_veh2", 400, 1000)
            .unwrap();
        assert_eq!(dc.immediate_credit, 55_000);
        assert_eq!(dc.b_base_after, -45_000);
        assert_eq!(dc.s_spent_after, 45_000);
        assert_eq!(dc.dispute_locked_after, 30_000);
        assert_eq!(dc.dispute_locked_total_after, 30_000);
        let expected_c13 = pedersen_commit_big(&g, &h, 150_000, &(r1.clone() + r3.clone()));
        assert_eq!((dc.pool_cx_after.clone(), dc.pool_cy_after.clone()), expected_c13.to_dec_strings());
        let snap_dc = ledger.account_snapshot("fleet").unwrap();
        assert_eq!(snap_dc.active_count, 3); // v1, v3, a0
        assert_eq!(snap_dc.dispute_escrow_count, 1); // v2
        assert_eq!(snap_dc.closed_count, 0);

        // 2. Immediately at t_cash, Arrival A uses the freed D - U* = 55,000!
        //    New B_base = -45,000 - 100,000 = -145,000; S_spent = 145,000 <= R_pool'(150,000)!
        //    (Notice: WITHOUT immediate credit of 55,000, S_spent would have been 200,000 > 150,000!)
        let arr_a = ledger
            .enroll_shortfall_arrival("fleet", "arr_A", 100_000, "gaA", &pk1, dc.pool_version, a0.spend_seq, &dc.pool_cx_after, &dc.pool_cy_after, 145_000, true, "paA", 405)
            .unwrap();
        assert_eq!(arr_a.b_base_after, -145_000);
        assert_eq!(arr_a.s_spent_after, 145_000);

        // 3. Exact Fast Close on Veh1 while S_spent = 145,000 > 0!
        //    Q_1 = 30,000, dispute_gap = 0, refund_wire = 0 -> immediate credit D - Q_1 = 70,000 at t_cash = 500.
        //    B_base'' = -145,000 + 70,000 = -75,000 (S_spent'' = 75,000 STILL POSITIVE!)
        //    R_pool'' = 150,000 - 60,000 = 90,000 >= 75,000!
        //    B_free'' = -75,000 + 90,000 = +15,000 = B_free_pre(5,000) + (D - Q_1 - R_1 = 10,000)!
        let fc = ledger
            .admit_zero_residual_fast_close("v1", 1, "s1_1", "term1", 30_000, 0, 0, true, "tx_fc_veh1", 500)
            .unwrap();
        assert_eq!(fc.immediate_credit, 70_000);
        assert_eq!(fc.b_base_after, -75_000);
        assert_eq!(fc.s_spent_after, 75_000);
        assert_eq!((fc.pool_cx_after.clone(), fc.pool_cy_after.clone()), (c3x.clone(), c3y.clone()));

        // 4. Resolve Veh2's DISPUTE_ESCROW before grace deadline with signed Q_true = 20,000 in [15,000, 45,000]!
        //    Unlocks U* - Q_true = 45,000 - 20,000 = 25,000 at t_resolve = 600!
        //    B_base''' = -75,000 + 25,000 = -50,000; S_spent''' = 50,000; R_pool''' = 90,000; B_free = +40,000!
        let opening_hash = "open_v2_missing_slot_sha256_abc";
        let sig_hex = sign_dispute_resolution(&sk2, "v2", 15_000, 30_000, 20_000, opening_hash);
        let res = ledger
            .resolve_dispute_escrow("v2", Some(20_000), Some(opening_hash), Some(&sig_hex), 600)
            .unwrap();
        assert_eq!(res.mode, "RESOLVED");
        assert_eq!(res.q_final, 20_000);
        assert_eq!(res.unlocked_credit, 25_000);
        assert_eq!(res.b_base_after, -50_000);
        assert_eq!(res.s_spent_after, 50_000);
        assert_eq!(res.dispute_locked_total_after, 0);

        let snap_final = ledger.account_snapshot("fleet").unwrap();
        assert_eq!(snap_final.active_count, 3); // v3, a0, arr_A
        assert_eq!(snap_final.dispute_escrow_count, 0);
        assert_eq!(snap_final.closed_count, 2); // v1, v2
        // Exact conservation: 300,000 - (30,000 + 20,000) - 3*100,000 = -50,000!
        assert_eq!(snap_final.b_base, 300_000 - (30_000 + 20_000) - 3 * 100_000);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_dispute_escrow_expiry_zero_uncovered_risk_and_zero_deficit() {
        let (dir, db) = tmp_db("expiry");
        let mut ledger = UnifiedPoolLedger::open(&db).unwrap();
        let (_sk, pk) = test_signing_key(0x44);

        ledger.fund("fleet_exp", 100_000).unwrap();
        ledger.enroll_base_solvent("fleet_exp", "v_exp", 100_000, "g0", &pk, 10).unwrap();
        let g = BjAffine::base8();
        let h = BjAffine::pedersen_h();
        let r = BigUint::from(7777u64);
        let (cx, cy) = pedersen_commit_big(&g, &h, 25_000, &r).to_dec_strings();
        ledger.admit_pool_update("v_exp", 0, "g0", "s1", &cx, &cy, "t2", true, "p1", 20).unwrap();

        // Provisional close: L* = 20,000, gap = 35,000 => U* = 55,000; immediate credit = 45,000; deadline = 500
        let dc = ledger
            .admit_provisional_dispute_close("v_exp", 1, "s1", "term", 20_000, 35_000, 0, true, "tx_dc", 100, 500)
            .unwrap();
        assert_eq!(dc.b_base_after, 45_000);
        assert_eq!(dc.dispute_locked_total_after, 35_000);

        // Premature expiry before deadline MUST fail byte-identically
        let h_pre = ledger.canonical_state_sha256("fleet_exp").unwrap();
        let err_early = ledger.resolve_dispute_escrow("v_exp", None, None, None, 500).unwrap_err();
        assert!(err_early.starts_with("dispute_grace_not_expired"));
        assert_eq!(h_pre, ledger.canonical_state_sha256("fleet_exp").unwrap());

        // Expiry after deadline (now_ts = 501 > 500): settles at U* = 55,000, unlock = 0, b_base unchanged (45,000)!
        let exp = ledger.resolve_dispute_escrow("v_exp", None, None, None, 501).unwrap();
        assert_eq!(exp.mode, "EXPIRED");
        assert_eq!(exp.q_final, 55_000);
        assert_eq!(exp.unlocked_credit, 0);
        assert_eq!(exp.b_base_after, 45_000);
        assert_eq!(exp.s_spent_after, 0);
        assert_eq!(exp.dispute_locked_total_after, 0);

        // Double expiry/resolution MUST fail byte-identically
        let h_post = ledger.canonical_state_sha256("fleet_exp").unwrap();
        let err_dup = ledger.resolve_dispute_escrow("v_exp", None, None, None, 600).unwrap_err();
        assert!(err_dup.starts_with("session_not_in_dispute_escrow"));
        assert_eq!(h_post, ledger.canonical_state_sha256("fleet_exp").unwrap());

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_atomic_byte_identical_rejections_all_negative_guards() {
        let (dir, db) = tmp_db("neg_guards");
        let mut ledger = UnifiedPoolLedger::open(&db).unwrap();
        let (sk1, pk1) = test_signing_key(0x55);
        let (sk_wrong, _pk_wrong) = test_signing_key(0x66);

        ledger.fund("fleet_neg", 200_000).unwrap();
        ledger.enroll_base_solvent("fleet_neg", "v1", 100_000, "g1", &pk1, 1).unwrap();
        ledger.enroll_base_solvent("fleet_neg", "v2", 100_000, "g2", &pk1, 2).unwrap();

        let g = BjAffine::base8();
        let h = BjAffine::pedersen_h();
        let (c1x, c1y) = pedersen_commit_big(&g, &h, 50_000, &BigUint::from(123u64)).to_dec_strings();
        let u1 = ledger.admit_pool_update("v1", 0, "g1", "s1", &c1x, &c1y, "t1", true, "p1", 10).unwrap();

        // 1. Non-zero refund wire on fast close -> rejected byte-identically
        let h0 = ledger.canonical_state_sha256("fleet_neg").unwrap();
        let e1 = ledger.admit_zero_residual_fast_close("v1", 1, "s1", "t1", 20_000, 30_000, 0, true, "tx", 20).unwrap_err();
        assert!(e1.starts_with("residual_leak_rejected"));
        assert_eq!(h0, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 2. Non-zero dispute_gap on fast close -> rejected byte-identically
        let e2 = ledger.admit_zero_residual_fast_close("v1", 1, "s1", "t1", 20_000, 0, 5_000, true, "tx", 20).unwrap_err();
        assert!(e2.starts_with("nonzero_dispute_gap_for_fast_close"));
        assert_eq!(h0, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 3. Non-zero refund wire on provisional dispute close -> rejected byte-identically
        let e3 = ledger.admit_provisional_dispute_close("v1", 1, "s1", "t1", 10_000, 20_000, 1, true, "tx", 20, 100).unwrap_err();
        assert!(e3.starts_with("residual_leak_rejected"));
        assert_eq!(h0, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 4. Tampered L*/dispute_gap (gap==0, negative L*, or L*+gap > deposit) -> rejected byte-identically
        let e4a = ledger.admit_provisional_dispute_close("v1", 1, "s1", "t1", 10_000, 0, 0, true, "tx", 20, 100).unwrap_err();
        assert!(e4a.starts_with("invalid_dispute_gap"));
        let e4b = ledger.admit_provisional_dispute_close("v1", 1, "s1", "t1", -1, 10_000, 0, true, "tx", 20, 100).unwrap_err();
        assert!(e4b.starts_with("invalid_dispute_bounds"));
        let e4c = ledger.admit_provisional_dispute_close("v1", 1, "s1", "t1", 60_000, 50_000, 0, true, "tx", 20, 100).unwrap_err();
        assert!(e4c.starts_with("invalid_dispute_bounds"));
        assert_eq!(h0, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 5. Stale pool_version shortfall -> rejected byte-identically
        let e5 = ledger.enroll_shortfall_arrival("fleet_neg", "a_stale", 50_000, "ga", &pk1, u1.pool_version - 1, 0, &c1x, &c1y, 50_000, true, "pa", 25).unwrap_err();
        assert!(e5.starts_with("stale_pool_version"));
        assert_eq!(h0, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // Admit valid provisional dispute close on v1: L*=10,000, gap=20,000 => U*=30,000, deadline=100
        ledger.admit_provisional_dispute_close("v1", 1, "s1", "t1", 10_000, 20_000, 0, true, "tx_ok", 30, 100).unwrap();
        let h_escrow = ledger.canonical_state_sha256("fleet_neg").unwrap();

        // 6. Out-of-range resolution (q < L* and q > U*) -> rejected byte-identically
        let sig_lo = sign_dispute_resolution(&sk1, "v1", 10_000, 20_000, 9_999, "oh");
        let e6a = ledger.resolve_dispute_escrow("v1", Some(9_999), Some("oh"), Some(&sig_lo), 50).unwrap_err();
        assert!(e6a.starts_with("out_of_range_resolution"));
        let sig_hi = sign_dispute_resolution(&sk1, "v1", 10_000, 20_000, 30_001, "oh");
        let e6b = ledger.resolve_dispute_escrow("v1", Some(30_001), Some("oh"), Some(&sig_hi), 50).unwrap_err();
        assert!(e6b.starts_with("out_of_range_resolution"));
        assert_eq!(h_escrow, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 7. Forged Ed25519 signature (wrong signer key) -> rejected byte-identically
        let sig_bad = sign_dispute_resolution(&sk_wrong, "v1", 10_000, 20_000, 15_000, "oh");
        let e7 = ledger.resolve_dispute_escrow("v1", Some(15_000), Some("oh"), Some(&sig_bad), 50).unwrap_err();
        assert!(e7.starts_with("invalid_resolution_signature"));
        assert_eq!(h_escrow, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 8. Late resolution after grace deadline -> rejected byte-identically
        let sig_ok = sign_dispute_resolution(&sk1, "v1", 10_000, 20_000, 15_000, "oh");
        let e8 = ledger.resolve_dispute_escrow("v1", Some(15_000), Some("oh"), Some(&sig_ok), 101).unwrap_err();
        assert!(e8.starts_with("dispute_grace_expired"));
        assert_eq!(h_escrow, ledger.canonical_state_sha256("fleet_neg").unwrap());

        // 9. Valid resolution commits cleanly
        ledger.resolve_dispute_escrow("v1", Some(15_000), Some("oh"), Some(&sig_ok), 80).unwrap();

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_single_query_tear_free_concurrent_snapshots() {
        let (dir, db) = tmp_db("tear_free");
        let mut ledger = UnifiedPoolLedger::open(&db).unwrap();
        let (sk, pk) = test_signing_key(0x77);
        ledger.fund("fleet_conc", 10_000_000).unwrap();

        let done = Arc::new(AtomicBool::new(false));
        let mut readers = Vec::new();
        for _ in 0..2 {
            let db_r = db.clone();
            let done_r = Arc::clone(&done);
            readers.push(thread::spawn(move || {
                let ro = UnifiedPoolLedger::open_readonly(&db_r).unwrap();
                let mut reads = 0usize;
                while !done_r.load(Ordering::Relaxed) || reads < 50 {
                    let snap = ro.account_snapshot("fleet_conc").unwrap();
                    // Every cycle adds 1 session, puts it in DISPUTE_ESCROW (lock=100), then CLOSED (Q=200).
                    // Exact invariant across single-query snapshot:
                    //   total_sessions = active_count + dispute_escrow_count + closed_count
                    //   dispute_locked_total == dispute_escrow_count * 100
                    //   b_base == 10_000_000 - active_count*1000 - dispute_escrow_count*300 - closed_count*200
                    assert_eq!(snap.dispute_locked_total, snap.dispute_escrow_count * 100);
                    let expected_b = 10_000_000
                        - snap.active_count * 1_000
                        - snap.dispute_escrow_count * 300
                        - snap.closed_count * 200;
                    assert_eq!(snap.b_base, expected_b, "torn snapshot observed: {:?}", snap);
                    reads += 1;
                }
                reads
            }));
        }

        for i in 0..40 {
            let sid = format!("s_{}", i);
            ledger.enroll_base_solvent("fleet_conc", &sid, 1_000, "g", &pk, i * 10 + 1).unwrap();
            ledger
                .admit_provisional_dispute_close(&sid, 0, "g", "t", 200, 100, 0, true, "tx", i * 10 + 2, 100_000)
                .unwrap();
            let sig = sign_dispute_resolution(&sk, &sid, 200, 100, 200, "oh");
            ledger
                .resolve_dispute_escrow(&sid, Some(200), Some("oh"), Some(&sig), i * 10 + 3)
                .unwrap();
        }
        done.store(true, Ordering::Relaxed);
        for h in readers {
            let cnt = h.join().unwrap();
            assert!(cnt >= 50);
        }

        let final_snap = ledger.account_snapshot("fleet_conc").unwrap();
        assert_eq!(final_snap.active_count, 0);
        assert_eq!(final_snap.dispute_escrow_count, 0);
        assert_eq!(final_snap.closed_count, 40);
        assert_eq!(final_snap.dispute_locked_total, 0);
        assert_eq!(final_snap.b_base, 10_000_000 - 40 * 200);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
