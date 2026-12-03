//! CLI runner executing deterministic real-proof cross-relation transactions on UnifiedPoolLedger
//! with native Rust `ark-bn254` Groth16 single & 1-FE cross-relation batch pairing verification,
//! single-proof Zero-Residual-Leak Fast-Close & Provisional Dual-[L_*,U^*] Dispute Escrow,
//! Ed25519-authenticated dispute resolution, and single-query tear-free SQLite WAL CAS snapshots.

use ed25519_dalek::SigningKey;
use perc_pool_ledger::groth16::{
    parse_public_file, verify_batch_single_fe, verify_single, BatchItem, ParsedProof,
    PreparedRelationVk,
};
use perc_pool_ledger::unified_ledger::{sign_dispute_resolution, UnifiedPoolLedger};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Instant;

#[derive(Debug, Deserialize)]
struct TxPlan {
    account: String,
    initial_funding_b0: i64,
    db_path: String,
    vks: HashMap<String, String>,
    steps: Vec<TxStep>,
}

#[derive(Debug, Deserialize)]
#[serde(tag = "op")]
enum TxStep {
    EnrollBase {
        step_id: String,
        sid: String,
        deposit: i64,
        genesis_state: String,
        dispute_pubkey_hex: String,
        event_ts: i64,
    },
    PoolUpdate {
        step_id: String,
        sid: String,
        expected_rev: i64,
        expected_state: String,
        relation: String,
        proof_path: String,
        public_path: String,
        sid_idx: usize,
        rev_idx: usize,
        prev_state_idx: usize,
        next_state_idx: usize,
        c_delta_x_idx: usize,
        c_delta_y_idx: usize,
        charge_idx: Option<usize>,
        event_ts: i64,
    },
    ShortfallArrival {
        step_id: String,
        sid: String,
        deposit: i64,
        genesis_state: String,
        dispute_pubkey_hex: String,
        expected_pool_version: i64,
        expected_spend_seq: i64,
        expect_reject: bool,
        relation: String,
        proof_path: String,
        public_path: String,
        event_ts: i64,
    },
    ZeroResidualFastClose {
        step_id: String,
        sid: String,
        expected_rev: i64,
        expected_state: String,
        relation: String,
        proof_path: String,
        public_path: String,
        sid_idx: usize,
        rev_idx: usize,
        prev_state_idx: usize,
        terminal_state_idx: usize,
        charge_idx: usize,
        refund_wire_idx: usize,
        dispute_gap_idx: Option<usize>,
        #[serde(default)]
        override_refund_wire: Option<i64>,
        #[serde(default)]
        override_dispute_gap: Option<i64>,
        t_cash: i64,
        expect_reject: bool,
    },
    ProvisionalDisputeClose {
        step_id: String,
        sid: String,
        expected_rev: i64,
        expected_state: String,
        relation: String,
        proof_path: String,
        public_path: String,
        sid_idx: usize,
        rev_idx: usize,
        prev_state_idx: usize,
        terminal_state_idx: usize,
        lower_bound_idx: usize,
        dispute_gap_idx: usize,
        refund_wire_idx: usize,
        #[serde(default)]
        override_lower_bound: Option<i64>,
        #[serde(default)]
        override_dispute_gap: Option<i64>,
        #[serde(default)]
        override_refund_wire: Option<i64>,
        t_cash: i64,
        grace_deadline_ts: i64,
        expect_reject: bool,
    },
    ResolveDisputeEscrow {
        step_id: String,
        sid: String,
        q_true: Option<i64>,
        opening_hash: Option<String>,
        sig_hex: Option<String>,
        now_ts: i64,
        expect_reject: bool,
    },
}

fn sha256_file(p: &Path) -> Result<String, String> {
    let bytes = fs::read(p).map_err(|e| format!("read {}: {}", p.display(), e))?;
    let mut h = Sha256::new();
    h.update(&bytes);
    Ok(hex::encode(h.finalize()))
}

fn cmd_sign_resolve(args: &[String]) {
    // Usage: sign-resolve <seed_hex_32B> <sid> <lower_bound> <dispute_gap> <q_true> <opening_hash>
    if args.len() != 8 {
        eprintln!("Usage: {} sign-resolve <seed_hex_32B> <sid> <lower_bound> <dispute_gap> <q_true> <opening_hash>", args[0]);
        std::process::exit(2);
    }
    let seed_bytes = hex::decode(&args[2]).expect("seed hex");
    let seed_arr: [u8; 32] = seed_bytes.try_into().expect("32-byte seed");
    let sk = SigningKey::from_bytes(&seed_arr);
    let pk_hex = hex::encode(sk.verifying_key().to_bytes());
    let sid = &args[3];
    let lower_bound: i64 = args[4].parse().expect("lower_bound");
    let dispute_gap: i64 = args[5].parse().expect("dispute_gap");
    let q_true: i64 = args[6].parse().expect("q_true");
    let opening_hash = &args[7];
    let sig_hex = sign_dispute_resolution(&sk, sid, lower_bound, dispute_gap, q_true, opening_hash);
    println!(
        "{}",
        serde_json::json!({
            "pubkey_hex": pk_hex,
            "sig_hex": sig_hex,
        })
    );
}

fn cmd_pubkey(args: &[String]) {
    if args.len() != 3 {
        eprintln!("Usage: {} pubkey <seed_hex_32B>", args[0]);
        std::process::exit(2);
    }
    let seed_bytes = hex::decode(&args[2]).expect("seed hex");
    let seed_arr: [u8; 32] = seed_bytes.try_into().expect("32-byte seed");
    let sk = SigningKey::from_bytes(&seed_arr);
    println!("{}", hex::encode(sk.verifying_key().to_bytes()));
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() >= 2 && args[1] == "sign-resolve" {
        cmd_sign_resolve(&args);
        return;
    }
    if args.len() >= 2 && args[1] == "pubkey" {
        cmd_pubkey(&args);
        return;
    }
    if args.len() != 4 || args[1] != "replay-tx" {
        eprintln!(
            "Usage: {} replay-tx <tx_plan.json> <out_trace.json> | sign-resolve ... | pubkey ...",
            args[0]
        );
        std::process::exit(2);
    }
    let plan_path = PathBuf::from(&args[2]);
    let out_path = PathBuf::from(&args[3]);

    let plan: TxPlan = serde_json::from_str(
        &fs::read_to_string(&plan_path).expect("read tx_plan.json"),
    )
    .expect("parse tx_plan.json");

    let mut vks: HashMap<String, Arc<PreparedRelationVk>> = HashMap::new();
    for (rel, vkp) in &plan.vks {
        let vk = PreparedRelationVk::from_file(rel, Path::new(vkp))
            .unwrap_or_else(|e| panic!("load VK {}: {}", rel, e));
        vks.insert(rel.clone(), Arc::new(vk));
    }

    let db_path = PathBuf::from(&plan.db_path);
    let _ = fs::remove_file(&db_path);
    let _ = fs::remove_file(db_path.with_extension("sqlite-wal"));
    let _ = fs::remove_file(db_path.with_extension("sqlite-shm"));
    let mut ledger = UnifiedPoolLedger::open(&db_path).expect("open ledger");
    let init_snap = ledger.fund(&plan.account, plan.initial_funding_b0).expect("fund");

    let mut step_traces = Vec::new();
    let mut all_real_batch_items: Vec<BatchItem> = Vec::new();

    for step in plan.steps {
        match step {
            TxStep::EnrollBase {
                step_id,
                sid,
                deposit,
                genesis_state,
                dispute_pubkey_hex,
                event_ts,
            } => {
                let snap = ledger
                    .enroll_base_solvent(
                        &plan.account,
                        &sid,
                        deposit,
                        &genesis_state,
                        &dispute_pubkey_hex,
                        event_ts,
                    )
                    .expect("enroll base");
                let db_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                step_traces.push(serde_json::json!({
                    "step_id": step_id,
                    "op": "EnrollBase",
                    "sid": sid,
                    "deposit": deposit,
                    "event_ts": event_ts,
                    "status": "ADMITTED",
                    "account_after": snap,
                    "db_canonical_sha256": db_sha,
                }));
            }
            TxStep::PoolUpdate {
                step_id,
                sid,
                expected_rev,
                expected_state,
                relation,
                proof_path,
                public_path,
                sid_idx,
                rev_idx,
                prev_state_idx,
                next_state_idx,
                c_delta_x_idx,
                c_delta_y_idx,
                charge_idx,
                event_ts,
            } => {
                let pf = ParsedProof::from_file(Path::new(&proof_path)).expect("parse proof");
                let (pub_strs, pub_frs) = parse_public_file(Path::new(&public_path)).expect("parse public");
                let t_v = Instant::now();
                let ok = verify_single(&vks[&relation], &pf, &pub_frs);
                let verify_ms = t_v.elapsed().as_secs_f64() * 1e3;
                assert!(ok, "Rust ark-bn254 verify_single failed for {}", step_id);
                assert_eq!(pub_strs[sid_idx], sid, "sid mismatch in {}", step_id);
                assert_eq!(
                    pub_strs[rev_idx].parse::<i64>().expect("rev int"),
                    expected_rev,
                    "revision mismatch in {}",
                    step_id
                );
                assert_eq!(pub_strs[prev_state_idx], expected_state, "prevState mismatch in {}", step_id);
                if let Some(cidx) = charge_idx {
                    assert_eq!(pub_strs[cidx], "0", "pool update charge must be 0 in {}", step_id);
                }

                let pf_sha = sha256_file(Path::new(&proof_path)).unwrap();
                let pb_sha = sha256_file(Path::new(&public_path)).unwrap();
                all_real_batch_items.push(BatchItem {
                    relation: relation.clone(),
                    proof: pf,
                    public_inputs: pub_frs,
                });

                let rcpt = ledger
                    .admit_pool_update(
                        &sid,
                        expected_rev,
                        &expected_state,
                        &pub_strs[next_state_idx],
                        &pub_strs[c_delta_x_idx],
                        &pub_strs[c_delta_y_idx],
                        &relation,
                        ok,
                        &pf_sha,
                        event_ts,
                    )
                    .expect("admit pool update");
                let snap = ledger.account_snapshot(&plan.account).unwrap();
                let db_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                step_traces.push(serde_json::json!({
                    "step_id": step_id,
                    "op": "PoolUpdate",
                    "sid": sid,
                    "relation": relation,
                    "event_ts": event_ts,
                    "rust_ark_bn254_verified": ok,
                    "rust_verify_ms": verify_ms,
                    "proof_sha256": pf_sha,
                    "public_sha256": pb_sha,
                    "public_c_delta_x": pub_strs[c_delta_x_idx],
                    "public_c_delta_y": pub_strs[c_delta_y_idx],
                    "public_next_state": pub_strs[next_state_idx],
                    "status": "ADMITTED",
                    "receipt": rcpt,
                    "account_after": snap,
                    "db_canonical_sha256": db_sha,
                }));
            }
            TxStep::ShortfallArrival {
                step_id,
                sid,
                deposit,
                genesis_state,
                dispute_pubkey_hex,
                expected_pool_version,
                expected_spend_seq,
                expect_reject,
                relation,
                proof_path,
                public_path,
                event_ts,
            } => {
                let db_before_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let pf = ParsedProof::from_file(Path::new(&proof_path)).expect("parse proof");
                let (pub_strs, pub_frs) = parse_public_file(Path::new(&public_path)).expect("parse public");
                let t_v = Instant::now();
                let ok = verify_single(&vks[&relation], &pf, &pub_frs);
                let verify_ms = t_v.elapsed().as_secs_f64() * 1e3;
                assert!(ok, "Rust ark-bn254 verify_single failed for {}", step_id);

                let pf_sha = sha256_file(Path::new(&proof_path)).unwrap();
                let pb_sha = sha256_file(Path::new(&public_path)).unwrap();
                let sigma: i64 = pub_strs[2].parse().expect("sigma int");
                all_real_batch_items.push(BatchItem {
                    relation: relation.clone(),
                    proof: pf,
                    public_inputs: pub_frs,
                });

                let res = ledger.enroll_shortfall_arrival(
                    &plan.account,
                    &sid,
                    deposit,
                    &genesis_state,
                    &dispute_pubkey_hex,
                    expected_pool_version,
                    expected_spend_seq,
                    &pub_strs[0],
                    &pub_strs[1],
                    sigma,
                    ok,
                    &pf_sha,
                    event_ts,
                );
                let db_after_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let snap = ledger.account_snapshot(&plan.account).unwrap();

                if expect_reject {
                    let err = res.expect_err("expected stale rejection");
                    assert_eq!(db_before_sha, db_after_sha, "rejected tx MUST leave DB byte-identical");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ShortfallArrival",
                        "sid": sid,
                        "relation": relation,
                        "event_ts": event_ts,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "proven_sigma": sigma,
                        "expected_pool_version": expected_pool_version,
                        "expected_spend_seq": expected_spend_seq,
                        "status": "REJECTED_ATOMIC",
                        "error": err,
                        "db_byte_identical_before_after": db_before_sha == db_after_sha,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                } else {
                    let rcpt = res.expect("shortfall arrival must admit");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ShortfallArrival",
                        "sid": sid,
                        "relation": relation,
                        "event_ts": event_ts,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "proven_sigma": sigma,
                        "expected_pool_version": expected_pool_version,
                        "expected_spend_seq": expected_spend_seq,
                        "status": "ADMITTED",
                        "receipt": rcpt,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                }
            }
            TxStep::ZeroResidualFastClose {
                step_id,
                sid,
                expected_rev,
                expected_state,
                relation,
                proof_path,
                public_path,
                sid_idx,
                rev_idx,
                prev_state_idx,
                terminal_state_idx,
                charge_idx,
                refund_wire_idx,
                dispute_gap_idx,
                override_refund_wire,
                override_dispute_gap,
                t_cash,
                expect_reject,
            } => {
                let db_before_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let pf = ParsedProof::from_file(Path::new(&proof_path)).expect("parse proof");
                let (pub_strs, pub_frs) = parse_public_file(Path::new(&public_path)).expect("parse public");
                let t_v = Instant::now();
                let ok = verify_single(&vks[&relation], &pf, &pub_frs);
                let verify_ms = t_v.elapsed().as_secs_f64() * 1e3;
                assert!(ok, "Rust ark-bn254 verify_single failed for {}", step_id);

                assert_eq!(pub_strs[sid_idx], sid, "fast close sid mismatch");
                assert_eq!(pub_strs[rev_idx].parse::<i64>().expect("rev"), expected_rev, "fast close rev mismatch");
                assert_eq!(pub_strs[prev_state_idx], expected_state, "fast close prevState mismatch");

                let pf_sha = sha256_file(Path::new(&proof_path)).unwrap();
                let pb_sha = sha256_file(Path::new(&public_path)).unwrap();
                all_real_batch_items.push(BatchItem {
                    relation: relation.clone(),
                    proof: pf,
                    public_inputs: pub_frs,
                });

                let wire_charge: i64 = pub_strs[charge_idx].parse().expect("charge");
                let wire_refund: i64 = pub_strs[refund_wire_idx].parse().expect("refund_wire");
                let wire_gap: i64 = match dispute_gap_idx {
                    Some(idx) => pub_strs[idx].parse().expect("dispute_gap"),
                    None => 0,
                };
                let terminal_state = pub_strs[terminal_state_idx].clone();

                let eff_refund = if expect_reject {
                    override_refund_wire.unwrap_or(wire_refund)
                } else {
                    assert!(override_refund_wire.is_none());
                    wire_refund
                };
                let eff_gap = if expect_reject {
                    override_dispute_gap.unwrap_or(wire_gap)
                } else {
                    assert!(override_dispute_gap.is_none());
                    wire_gap
                };

                let res = ledger.admit_zero_residual_fast_close(
                    &sid,
                    expected_rev,
                    &expected_state,
                    &terminal_state,
                    wire_charge,
                    eff_refund,
                    eff_gap,
                    ok,
                    &pf_sha,
                    t_cash,
                );
                let db_after_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let snap = ledger.account_snapshot(&plan.account).unwrap();

                if expect_reject {
                    let err = res.expect_err("expected fast close rejection");
                    assert_eq!(db_before_sha, db_after_sha, "rejected fast close MUST leave DB byte-identical");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ZeroResidualFastClose",
                        "sid": sid,
                        "relation": relation,
                        "t_cash": t_cash,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "public_q_charge": wire_charge,
                        "submitted_refund_wire": eff_refund,
                        "submitted_dispute_gap": eff_gap,
                        "status": "REJECTED_ATOMIC",
                        "error": err,
                        "db_byte_identical_before_after": db_before_sha == db_after_sha,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                } else {
                    let rcpt = res.expect("fast close must admit");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ZeroResidualFastClose",
                        "sid": sid,
                        "relation": relation,
                        "t_cash": t_cash,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "public_q_charge": wire_charge,
                        "public_refund_wire": wire_refund,
                        "public_dispute_gap": wire_gap,
                        "zero_residual_leak_enforced": wire_refund == 0,
                        "emitted_public_tuple": [sid, wire_charge, 0, pf_sha, rcpt.pool_version],
                        "status": "ADMITTED",
                        "receipt": rcpt,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                }
            }
            TxStep::ProvisionalDisputeClose {
                step_id,
                sid,
                expected_rev,
                expected_state,
                relation,
                proof_path,
                public_path,
                sid_idx,
                rev_idx,
                prev_state_idx,
                terminal_state_idx,
                lower_bound_idx,
                dispute_gap_idx,
                refund_wire_idx,
                override_lower_bound,
                override_dispute_gap,
                override_refund_wire,
                t_cash,
                grace_deadline_ts,
                expect_reject,
            } => {
                let db_before_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let pf = ParsedProof::from_file(Path::new(&proof_path)).expect("parse proof");
                let (pub_strs, pub_frs) = parse_public_file(Path::new(&public_path)).expect("parse public");
                let t_v = Instant::now();
                let ok = verify_single(&vks[&relation], &pf, &pub_frs);
                let verify_ms = t_v.elapsed().as_secs_f64() * 1e3;
                assert!(ok, "Rust ark-bn254 verify_single failed for {}", step_id);

                assert_eq!(pub_strs[sid_idx], sid, "dispute close sid mismatch");
                assert_eq!(pub_strs[rev_idx].parse::<i64>().expect("rev"), expected_rev, "dispute close rev mismatch");
                assert_eq!(pub_strs[prev_state_idx], expected_state, "dispute close prevState mismatch");

                let pf_sha = sha256_file(Path::new(&proof_path)).unwrap();
                let pb_sha = sha256_file(Path::new(&public_path)).unwrap();
                all_real_batch_items.push(BatchItem {
                    relation: relation.clone(),
                    proof: pf,
                    public_inputs: pub_frs,
                });

                let wire_lb: i64 = pub_strs[lower_bound_idx].parse().expect("lower_bound");
                let wire_gap: i64 = pub_strs[dispute_gap_idx].parse().expect("dispute_gap");
                let wire_refund: i64 = pub_strs[refund_wire_idx].parse().expect("refund_wire");
                let terminal_state = pub_strs[terminal_state_idx].clone();

                let eff_lb = if expect_reject { override_lower_bound.unwrap_or(wire_lb) } else { wire_lb };
                let eff_gap = if expect_reject { override_dispute_gap.unwrap_or(wire_gap) } else { wire_gap };
                let eff_refund = if expect_reject { override_refund_wire.unwrap_or(wire_refund) } else { wire_refund };

                let res = ledger.admit_provisional_dispute_close(
                    &sid,
                    expected_rev,
                    &expected_state,
                    &terminal_state,
                    eff_lb,
                    eff_gap,
                    eff_refund,
                    ok,
                    &pf_sha,
                    t_cash,
                    grace_deadline_ts,
                );
                let db_after_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let snap = ledger.account_snapshot(&plan.account).unwrap();

                if expect_reject {
                    let err = res.expect_err("expected dispute close rejection");
                    assert_eq!(db_before_sha, db_after_sha, "rejected dispute close MUST leave DB byte-identical");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ProvisionalDisputeClose",
                        "sid": sid,
                        "relation": relation,
                        "t_cash": t_cash,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "submitted_lower_bound": eff_lb,
                        "submitted_dispute_gap": eff_gap,
                        "submitted_refund_wire": eff_refund,
                        "status": "REJECTED_ATOMIC",
                        "error": err,
                        "db_byte_identical_before_after": db_before_sha == db_after_sha,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                } else {
                    let rcpt = res.expect("provisional dispute close must admit");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ProvisionalDisputeClose",
                        "sid": sid,
                        "relation": relation,
                        "t_cash": t_cash,
                        "grace_deadline_ts": grace_deadline_ts,
                        "rust_ark_bn254_verified": ok,
                        "rust_verify_ms": verify_ms,
                        "proof_sha256": pf_sha,
                        "public_sha256": pb_sha,
                        "public_lower_bound": wire_lb,
                        "public_dispute_gap": wire_gap,
                        "public_upper_bound": wire_lb + wire_gap,
                        "public_refund_wire": wire_refund,
                        "zero_residual_leak_enforced": wire_refund == 0,
                        "emitted_public_tuple": [sid, wire_lb, wire_gap, pf_sha, rcpt.pool_version],
                        "status": "ADMITTED",
                        "receipt": rcpt,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                }
            }
            TxStep::ResolveDisputeEscrow {
                step_id,
                sid,
                q_true,
                opening_hash,
                sig_hex,
                now_ts,
                expect_reject,
            } => {
                let db_before_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let res = ledger.resolve_dispute_escrow(
                    &sid,
                    q_true,
                    opening_hash.as_deref(),
                    sig_hex.as_deref(),
                    now_ts,
                );
                let db_after_sha = ledger.canonical_state_sha256(&plan.account).unwrap();
                let snap = ledger.account_snapshot(&plan.account).unwrap();

                if expect_reject {
                    let err = res.expect_err("expected dispute resolution rejection");
                    assert_eq!(db_before_sha, db_after_sha, "rejected resolution MUST leave DB byte-identical");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ResolveDisputeEscrow",
                        "sid": sid,
                        "q_true": q_true,
                        "now_ts": now_ts,
                        "status": "REJECTED_ATOMIC",
                        "error": err,
                        "db_byte_identical_before_after": db_before_sha == db_after_sha,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                } else {
                    let rcpt = res.expect("dispute resolution must admit");
                    step_traces.push(serde_json::json!({
                        "step_id": step_id,
                        "op": "ResolveDisputeEscrow",
                        "sid": sid,
                        "q_true": q_true,
                        "opening_hash": opening_hash,
                        "t_resolve": now_ts,
                        "status": "ADMITTED",
                        "receipt": rcpt,
                        "db_canonical_sha256": db_after_sha,
                        "account_after": snap,
                    }));
                }
            }
        }
    }

    // Cross-relation batch-verify ALL real Groth16 proofs across the entire replay in 1 shared Final Exponentiation!
    let t_all = Instant::now();
    let all_batch_ok = verify_batch_single_fe(&vks, &all_real_batch_items);
    let all_batch_ms = t_all.elapsed().as_secs_f64() * 1e3;
    assert!(all_batch_ok, "global cross-relation 1-FE batch verify failed!");

    let final_snap = ledger.account_snapshot(&plan.account).unwrap();
    let out = serde_json::json!({
        "schema": "perc.unified.rust_replay_trace.v1",
        "status": "PASS",
        "initial_account": init_snap,
        "final_account": final_snap,
        "global_cross_relation_1fe_batch": {
            "total_real_groth16_proofs": all_real_batch_items.len(),
            "distinct_relations": vks.len(),
            "final_exponentiations": 1,
            "verified": all_batch_ok,
            "elapsed_ms": all_batch_ms,
        },
        "steps": step_traces,
    });
    fs::write(&out_path, serde_json::to_string_pretty(&out).unwrap() + "\n").expect("write out");
    println!(
        "RUST_V6_REPLAY_OK ({} real proofs verified in 1 FE: {:.2} ms)",
        all_real_batch_items.len(),
        all_batch_ms
    );
}
