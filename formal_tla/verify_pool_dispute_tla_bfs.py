#!/usr/bin/env python3
"""PERC unified TLA+/TLC + Standalone Python Explicit-State BFS Verifier for PoolDisputeLifecycle.tla.

1. Generates 6 injected negative mutant TLA+/CFG pairs from PoolDisputeLifecycle.tla (preserving
   every other line byte-for-byte) and runs live official TLC on all 6 mutants (plus parses the
   live safe TLC run).
2. Runs a standalone zero-dependency Python explicit-state BFS mirroring PoolDisputeLifecycle.tla
   and all 6 mutants, proving exact state-count parity (distinct_states, generated_states, depth)
   against live TLC and verifying non-vacuous reachability of every key lifecycle path.
3. Emits `tla_v6_ledger_mapping.json` mapping every Rust/SQLite UnifiedPoolLedger column & action 1-to-1
   to TLA+ variables, actions, invariants, mutants, and explicit model boundaries.
"""
from __future__ import annotations

from collections import deque
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

TLC_JAR = Path(
    "<redacted-path>"
    "2026-11-30/perc-release/formal_tla/tools/tla2tools.jar"
)

NUM_VEHICLES = 3
NUM_WORKERS = 2
INIT_B0 = 5
DEPOSIT = 3
EXACT_TOLL = 1
LOWER_BOUND = 0
UPPER_BOUND = 2
DISPUTE_GAP = UPPER_BOUND - LOWER_BOUND
MAX_REV = 1
MAX_DELTA = DEPOSIT - UPPER_BOUND
MAX_POOL_VER = NUM_VEHICLES * (MAX_REV + 4)

PH_NEW, PH_ACTIVE, PH_ESCROW, PH_CLOSED, PH_TIMEOUT = 0, 1, 2, 3, 4
K_IDLE, K_ARRIVE, K_UPDATE, K_FAST_CLOSE, K_DISPUTE_CLOSE = 0, 1, 2, 3, 4

IDLE_JOB = (K_IDLE, 0, 0, 0, 0, 0, 0)
INIT_TR = (False, 0, 0, False)


def max0(x: int) -> int:
    return x if x > 0 else 0


def init_state():
    # (bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq, staleSpendCount, vehicles, workers)
    # vehicle = (phase, rev, returned, sessionComm, sessionCharged, disputeLocked, credits_tuple, resolveCount, transcript_tuple)
    v0 = (PH_NEW, 0, 0, 0, 0, 0, (0,) * (MAX_REV + 1), 0, INIT_TR)
    return (
        INIT_B0,
        0,
        0,
        0,
        0,
        0,
        0,
        (v0,) * NUM_VEHICLES,
        (IDLE_JOB,) * NUM_WORKERS,
    )


def check_invariants(st):
    b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, workers = st
    viols = []

    # 1. ZeroOverdraft
    zo = b_base + c_pool >= 0 and s_spent == max0(-b_base) and c_pool >= s_spent
    if zo:
        for ph, rv, ret, comm, chg, dlock, creds, rcnt, tr in vehicles:
            if ret < 0 or chg < 0 or dlock < 0 or ret + chg + dlock > DEPOSIT:
                zo = False
                break
    if not zo:
        viols.append("ZeroOverdraft")

    # 2. SingleCreditPerRev (including single dispute resolution)
    sc = True
    for ph, rv, ret, comm, chg, dlock, creds, rcnt, tr in vehicles:
        if any(c > 1 for c in creds) or sum(creds) != rv or rcnt > 1:
            sc = False
            break
    if not sc:
        viols.append("SingleCreditPerRev")

    # 3. NoStaleShortfallSpend
    if stale_cnt != 0:
        viols.append("NoStaleShortfallSpend")

    # 4. ZeroResidualLeak
    if any(v[8][3] for v in vehicles):
        viols.append("ZeroResidualLeak")

    # 5. CloseAndEscrowConservation
    act_dep = sum(DEPOSIT for v in vehicles if v[0] == PH_ACTIVE)
    esc_up = sum(v[4] + v[5] for v in vehicles if v[0] == PH_ESCROW)
    cls_chg = sum(v[4] for v in vehicles if v[0] in (PH_CLOSED, PH_TIMEOUT))
    act_comm = sum(v[3] for v in vehicles if v[0] == PH_ACTIVE)
    esc_lock = sum(v[5] for v in vehicles if v[0] == PH_ESCROW)

    cc = (
        b_base == INIT_B0 - cls_chg - esc_up - act_dep
        and c_pool == act_comm
        and disp_tot == esc_lock
    )
    if cc:
        for ph, rv, ret, comm, chg, dlock, creds, rcnt, (emitted, pub_prim, pub_gap, leaks_r) in vehicles:
            if ph == PH_NEW:
                if comm != 0 or dlock != 0 or chg != 0 or rcnt != 0:
                    cc = False
                    break
            elif ph == PH_ACTIVE:
                if comm != ret or dlock != 0 or rcnt != 0:
                    cc = False
                    break
            elif ph == PH_ESCROW:
                if (
                    comm != 0
                    or chg != LOWER_BOUND
                    or dlock != DISPUTE_GAP
                    or chg + dlock != UPPER_BOUND
                    or not emitted
                    or pub_prim != LOWER_BOUND
                    or pub_gap != DISPUTE_GAP
                    or rcnt != 0
                ):
                    cc = False
                    break
            elif ph == PH_CLOSED:
                ok_fast = pub_gap == 0 and pub_prim == EXACT_TOLL and chg == EXACT_TOLL and rcnt == 0
                ok_disp = (
                    pub_gap == DISPUTE_GAP
                    and pub_prim == LOWER_BOUND
                    and LOWER_BOUND <= chg <= UPPER_BOUND
                    and rcnt == 1
                )
                if comm != 0 or dlock != 0 or not emitted or not (ok_fast or ok_disp):
                    cc = False
                    break
            elif ph == PH_TIMEOUT:
                if comm != 0 or dlock != 0 or chg != DEPOSIT - ret or chg < UPPER_BOUND or rcnt != 0:
                    cc = False
                    break
    if not cc:
        viols.append("CloseAndEscrowConservation")

    return viols


def successors(st, *, mutant: str | None = None):
    b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, workers = st
    out = []

    # 1. Vehicle-direct actions: EnrollBaseSolvent, ExpireDisputeEscrow, TimeoutSession, ResolveDisputeEscrow
    for idx in range(NUM_VEHICLES):
        ph, rv, ret, comm, chg, dlock, creds, rcnt, tr = vehicles[idx]

        # EnrollBaseSolvent
        if ph == PH_NEW and b_base >= DEPOSIT and p_ver < MAX_POOL_VER:
            nb = b_base - DEPOSIT
            nv = (PH_ACTIVE, rv, ret, comm, chg, dlock, creds, rcnt, tr)
            out.append((
                "EnrollBaseSolvent",
                (nb, c_pool, max0(-nb), disp_tot, p_ver + 1, s_seq, stale_cnt,
                 vehicles[:idx] + (nv,) + vehicles[idx + 1:], workers),
            ))

        # ExpireDisputeEscrow
        if ph == PH_ESCROW and p_ver < MAX_POOL_VER:
            nv = (PH_CLOSED, rv, ret, comm, UPPER_BOUND, 0, creds, rcnt + 1, tr)
            out.append((
                "ExpireDisputeEscrow",
                (b_base, c_pool, s_spent, disp_tot - dlock, p_ver + 1, s_seq, stale_cnt,
                 vehicles[:idx] + (nv,) + vehicles[idx + 1:], workers),
            ))

        # TimeoutSession
        if ph == PH_ACTIVE and p_ver < MAX_POOL_VER:
            q_to = DEPOSIT - ret
            nb = b_base + (DEPOSIT - q_to)
            nv = (PH_TIMEOUT, rv, ret, 0, q_to, dlock, creds, rcnt, tr)
            out.append((
                "TimeoutSession",
                (nb, c_pool - comm, max0(-nb), disp_tot, p_ver + 1, s_seq, stale_cnt,
                 vehicles[:idx] + (nv,) + vehicles[idx + 1:], workers),
            ))

        # ResolveDisputeEscrow
        can_resolve = (
            (ph == PH_ESCROW)
            if mutant != "DoubleResolveEscrow"
            else (ph == PH_ESCROW or (ph == PH_CLOSED and tr[2] == DISPUTE_GAP))
        )
        if can_resolve and p_ver < MAX_POOL_VER:
            for q in range(LOWER_BOUND, UPPER_BOUND + 1):
                unlock = UPPER_BOUND - q
                nb = b_base + unlock
                nv = (PH_CLOSED, rv, ret, comm, q, 0, creds, rcnt + 1, tr)
                new_disp = disp_tot - dlock if ph == PH_ESCROW else disp_tot
                out.append((
                    "ResolveDisputeEscrow",
                    (nb, c_pool, max0(-nb), new_disp, p_ver + 1, s_seq, stale_cnt,
                     vehicles[:idx] + (nv,) + vehicles[idx + 1:], workers),
                ))

    # 2. Worker actions
    for w in range(NUM_WORKERS):
        job = workers[w]
        if job[0] == K_IDLE:
            for idx in range(NUM_VEHICLES):
                ph, rv, ret, comm, chg, dlock, creds, rcnt, tr = vehicles[idx]
                if ph == PH_NEW and b_base < DEPOSIT:
                    req_sigma = DEPOSIT - b_base
                    if c_pool >= req_sigma:
                        nj = (K_ARRIVE, idx, 0, p_ver, s_seq, 0, req_sigma)
                        out.append((
                            "BeginVerifyShortfallArrival",
                            (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles,
                             workers[:w] + (nj,) + workers[w + 1:]),
                        ))
                if ph == PH_ACTIVE:
                    if rv < MAX_REV:
                        for d in range(MAX_DELTA + 1):
                            if ret + d <= DEPOSIT - UPPER_BOUND:
                                nj = (K_UPDATE, idx, rv, 0, 0, d, 0)
                                out.append((
                                    "BeginVerifyPoolUpdate",
                                    (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles,
                                     workers[:w] + (nj,) + workers[w + 1:]),
                                ))
                    if rv <= MAX_REV and ret <= DEPOSIT - EXACT_TOLL:
                        nj = (K_FAST_CLOSE, idx, rv, 0, 0, 0, 0)
                        out.append((
                            "BeginVerifyFastClose",
                            (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles,
                             workers[:w] + (nj,) + workers[w + 1:]),
                        ))
                    if rv <= MAX_REV and ret <= DEPOSIT - UPPER_BOUND:
                        nj = (K_DISPUTE_CLOSE, idx, rv, 0, 0, 0, 0)
                        out.append((
                            "BeginVerifyDisputeClose",
                            (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles,
                             workers[:w] + (nj,) + workers[w + 1:]),
                        ))
        else:
            kind, idx, exp_rev, exp_pv, exp_ss, d_r, sigma = job
            ph, rv, ret, comm, chg, dlock, creds, rcnt, tr = vehicles[idx]
            nw = workers[:w] + (IDLE_JOB,) + workers[w + 1:]

            if kind == K_ARRIVE:
                if mutant == "NoPoolVersionGuard":
                    if ph != PH_NEW or p_ver >= MAX_POOL_VER or s_seq >= NUM_VEHICLES:
                        out.append(("CommitArriveReject", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                    else:
                        nb = b_base - DEPOSIT
                        is_stale = (exp_pv != p_ver) or (exp_ss != s_seq)
                        nv = (PH_ACTIVE, rv, ret, comm, chg, dlock, creds, rcnt, tr)
                        out.append((
                            "CommitArriveNoPoolVer",
                            (nb, c_pool, max0(-nb), disp_tot, p_ver + 1, s_seq + 1,
                             stale_cnt + (1 if is_stale else 0),
                             vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                        ))
                else:
                    if (
                        ph != PH_NEW
                        or exp_pv != p_ver
                        or exp_ss != s_seq
                        or b_base >= DEPOSIT
                        or p_ver >= MAX_POOL_VER
                        or s_seq >= NUM_VEHICLES
                    ):
                        out.append(("CommitArriveRejectStale", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                    else:
                        nb = b_base - DEPOSIT
                        ns = max0(-nb)
                        if sigma == ns and c_pool >= ns:
                            nv = (PH_ACTIVE, rv, ret, comm, chg, dlock, creds, rcnt, tr)
                            out.append((
                                "CommitArriveShortfall",
                                (nb, c_pool, ns, disp_tot, p_ver + 1, s_seq + 1, stale_cnt,
                                 vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                            ))
            elif kind == K_UPDATE:
                if mutant == "NoRevCASGuard":
                    if ph != PH_ACTIVE or p_ver >= MAX_POOL_VER:
                        out.append(("CommitUpdateReject", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                    else:
                        nrv = rv + 1 if rv <= MAX_REV else rv
                        ncreds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                        nv = (ph, nrv, ret + d_r, comm + d_r, chg, dlock, ncreds, rcnt, tr)
                        out.append((
                            "CommitUpdateNoRevCAS",
                            (b_base, c_pool + d_r, s_spent, disp_tot, p_ver + 1, s_seq, stale_cnt,
                             vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                        ))
                else:
                    if ph != PH_ACTIVE or rv != exp_rev or p_ver >= MAX_POOL_VER:
                        out.append(("CommitUpdateRejectCAS", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                    else:
                        ncreds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                        nv = (ph, rv + 1, ret + d_r, comm + d_r, chg, dlock, ncreds, rcnt, tr)
                        out.append((
                            "CommitUpdate",
                            (b_base, c_pool + d_r, s_spent, disp_tot, p_ver + 1, s_seq, stale_cnt,
                             vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                        ))
            elif kind == K_FAST_CLOSE:
                if ph != PH_ACTIVE or rv != exp_rev or p_ver >= MAX_POOL_VER:
                    out.append(("CommitFastCloseRejectCAS", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                else:
                    nb = b_base + (DEPOSIT - EXACT_TOLL)
                    ncreds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                    leaks = mutant == "LeakingCloseResidual"
                    nv = (PH_CLOSED, rv + 1, ret, 0, EXACT_TOLL, 0, ncreds, rcnt, (True, EXACT_TOLL, 0, leaks))
                    new_cpool = c_pool if mutant == "NoDecommitClose" else c_pool - comm
                    out.append((
                        "CommitFastClose",
                        (nb, new_cpool, max0(-nb), disp_tot, p_ver + 1, s_seq, stale_cnt,
                         vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                    ))
            else:  # K_DISPUTE_CLOSE
                if ph != PH_ACTIVE or rv != exp_rev or p_ver >= MAX_POOL_VER:
                    out.append(("CommitDisputeCloseRejectCAS", (b_base, c_pool, s_spent, disp_tot, p_ver, s_seq, stale_cnt, vehicles, nw)))
                else:
                    credit = (DEPOSIT - LOWER_BOUND) if mutant == "OvercreditDisputeClose" else (DEPOSIT - UPPER_BOUND)
                    nb = b_base + credit
                    ncreds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                    leaks = mutant == "LeakingCloseResidual"
                    nv = (PH_ESCROW, rv + 1, ret, 0, LOWER_BOUND, DISPUTE_GAP, ncreds, rcnt, (True, LOWER_BOUND, DISPUTE_GAP, leaks))
                    new_cpool = c_pool if mutant == "NoDecommitClose" else c_pool - comm
                    out.append((
                        "CommitDisputeClose",
                        (nb, new_cpool, max0(-nb), disp_tot + DISPUTE_GAP, p_ver + 1, s_seq, stale_cnt,
                         vehicles[:idx] + (nv,) + vehicles[idx + 1:], nw),
                    ))
    return out


def run_bfs(mutant: str | None = None):
    t0 = time.perf_counter()
    s0 = init_state()
    visited = {s0}
    q = deque([(s0, 1)])
    gen = 1
    max_depth = 1
    counts: dict[str, int] = {}

    reached = {
        "fast_close_while_s_spent_gt_0": False,
        "dispute_close_while_s_spent_gt_0": False,
        "immediate_spend_during_dispute_escrow": False,
        "post_resolve_shortfall_arrival": False,
        "dispute_resolved_q_lt_upper": False,
        "dispute_expired_at_upper": False,
        "stale_pool_version_reject": False,
    }

    while q:
        st, d = q.popleft()
        if d > max_depth:
            max_depth = d
        any_escrow = any(v[0] == PH_ESCROW for v in st[7])
        any_resolved = any(v[0] == PH_CLOSED and v[7] == 1 for v in st[7])
        for act, nxt in successors(st, mutant=mutant):
            gen += 1
            counts[act] = counts.get(act, 0) + 1
            if act == "CommitArriveRejectStale":
                reached["stale_pool_version_reject"] = True
            if act == "CommitFastClose" and st[2] > 0:
                reached["fast_close_while_s_spent_gt_0"] = True
            if act == "CommitDisputeClose" and st[2] > 0:
                reached["dispute_close_while_s_spent_gt_0"] = True
            if act in ("EnrollBaseSolvent", "CommitArriveShortfall") and any_escrow:
                reached["immediate_spend_during_dispute_escrow"] = True
            if act == "CommitArriveShortfall" and any_resolved:
                reached["post_resolve_shortfall_arrival"] = True
            if act == "ResolveDisputeEscrow" and nxt[0] > st[0]:
                reached["dispute_resolved_q_lt_upper"] = True
            if act == "ExpireDisputeEscrow":
                reached["dispute_expired_at_upper"] = True

            if nxt not in visited:
                vs = check_invariants(nxt)
                if vs:
                    return {
                        "passed": False,
                        "first_violation": {"depth": d + 1, "action": act, "invariants": vs},
                        "distinct_states": len(visited) + 1,
                        "generated_states": gen,
                        "max_depth": d + 1,
                        "elapsed_s": round(time.perf_counter() - t0, 3),
                    }
                visited.add(nxt)
                q.append((nxt, d + 1))

    return {
        "passed": True,
        "first_violation": None,
        "distinct_states": len(visited),
        "generated_states": gen,
        "max_depth": max_depth,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "reachability_witnesses": reached,
        "action_counts": counts,
    }


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_tlc(path: Path) -> dict:
    txt = path.read_text(encoding="utf-8")
    ver = re.search(r"TLC2 Version ([^\n]+)", txt)
    st = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue\.", txt)
    dep = re.search(r"The depth of the complete state graph search is (\d+)\.", txt)
    viol = re.search(r"Error: Invariant (\w+) is violated\.", txt)
    return {
        "tlc_version": ver.group(1).strip() if ver else None,
        "no_error": "Model checking completed. No error has been found." in txt,
        "violated_invariant": viol.group(1) if viol else None,
        "generated_states": int(st.group(1)) if st else None,
        "distinct_states": int(st.group(2)) if st else None,
        "queue_left": int(st.group(3)) if st else None,
        "depth": int(dep.group(1)) if dep else None,
    }


def replace_once(src: str, old: str, new: str, tag: str) -> str:
    cnt = src.count(old)
    assert cnt == 1, f"Mutant {tag}: expected 1 occurrence, got {cnt} for:\n{old}"
    return src.replace(old, new, 1)


def build_mutants(here: Path) -> dict[str, dict]:
    base_tla = (here / "PoolDisputeLifecycle.tla").read_text(encoding="utf-8")
    base_cfg = (here / "PoolDisputeLifecycle.cfg").read_text(encoding="utf-8")

    specs = {}

    # Mutant 1: NoPoolVersionGuard
    m1 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_NoPoolVersionGuard", "m1_hdr")
    m1 = replace_once(
        m1,
        """           IF phase[v] # "NEW"
              \\/ job.expectedPoolVersion # poolVersion
              \\/ job.expectedSpendSeq # spendSeq
              \\/ bBase >= Deposit
              \\/ poolVersion >= MaxPoolVer
              \\/ spendSeq >= NumVehicles THEN
               \\* Atomic stale_pool_version rejection: ledger state is BYTE-IDENTICAL!
               /\\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               LET newBBase == bBase - Deposit
                   newSpent == MaxZero(-newBBase)
               IN /\\ job.sigma = newSpent
                  /\\ cPool >= newSpent
                  /\\ bBase'       = newBBase
                  /\\ sSpent'      = newSpent
                  /\\ poolVersion' = poolVersion + 1
                  /\\ spendSeq'    = spendSeq + 1
                  /\\ phase'       = [phase EXCEPT ![v] = "ACTIVE"]
                  /\\ workerJob'   = [workerJob EXCEPT ![w] = IdleJob]
                  /\\ UNCHANGED <<cPool, disputeLockedTotal, staleSpendCount, rev, returned,
                                 sessionComm, sessionCharged, disputeLocked, creditCount,
                                 resolveCount, closeTranscript>>""",
        """           IF phase[v] # "NEW" \\/ poolVersion >= MaxPoolVer \\/ spendSeq >= NumVehicles THEN
               /\\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               LET newBBase == bBase - Deposit
                   newSpent == MaxZero(-newBBase)
                   isStale  == (job.expectedPoolVersion # poolVersion) \\/ (job.expectedSpendSeq # spendSeq)
               IN /\\ bBase'           = newBBase
                  /\\ sSpent'          = newSpent
                  /\\ poolVersion'     = poolVersion + 1
                  /\\ spendSeq'        = spendSeq + 1
                  /\\ staleSpendCount' = staleSpendCount + (IF isStale THEN 1 ELSE 0)
                  /\\ phase'           = [phase EXCEPT ![v] = "ACTIVE"]
                  /\\ workerJob'       = [workerJob EXCEPT ![w] = IdleJob]
                  /\\ UNCHANGED <<cPool, disputeLockedTotal, rev, returned,
                                 sessionComm, sessionCharged, disputeLocked, creditCount,
                                 resolveCount, closeTranscript>>""",
        "NoPoolVersionGuard",
    )
    specs["NoPoolVersionGuard"] = {
        "tla": m1,
        "cfg": base_cfg,
        "removed_guard": "expectedPoolVersion == poolVersion /\\ expectedSpendSeq == spendSeq CAS guard in ARRIVE_SHORTFALL",
        "expected_invariants": ("NoStaleShortfallSpend", "ZeroOverdraft"),
    }

    # Mutant 2: NoDecommitClose
    m2 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_NoDecommitClose", "m2_hdr")
    m2 = replace_once(
        m2,
        """               IN /\\ bBase'           = newBBase
                  /\\ cPool'           = cPool - sessionComm[v]
                  /\\ sSpent'          = MaxZero(-newBBase)""",
        """               IN /\\ bBase'           = newBBase
                  /\\ cPool'           = cPool
                  /\\ sSpent'          = MaxZero(-newBBase)""",
        "NoDecommitClose_fast",
    )
    m2 = replace_once(
        m2,
        """               IN /\\ bBase'              = newBBase
                  /\\ cPool'              = cPool - sessionComm[v]
                  /\\ sSpent'             = MaxZero(-newBBase)""",
        """               IN /\\ bBase'              = newBBase
                  /\\ cPool'              = cPool
                  /\\ sSpent'             = MaxZero(-newBBase)""",
        "NoDecommitClose_dispute",
    )
    specs["NoDecommitClose"] = {
        "tla": m2,
        "cfg": base_cfg,
        "removed_guard": "Homomorphic C_pool <- C_pool - C_{R,v} decommitment on Fast-Close and Provisional Dispute Close",
        "expected_invariants": ("CloseAndEscrowConservation",),
    }

    # Mutant 3: NoRevCASGuard
    m3 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_NoRevCASGuard", "m3_hdr")
    m3 = replace_once(
        m3,
        """       ELSE IF job.kind = "UPDATE" THEN
           IF phase[v] # "ACTIVE" \\/ rev[v] # job.expectedRev \\/ poolVersion >= MaxPoolVer THEN""",
        """       ELSE IF job.kind = "UPDATE" THEN
           IF phase[v] # "ACTIVE" \\/ poolVersion >= MaxPoolVer THEN""",
        "NoRevCASGuard_cond",
    )
    m3 = replace_once(
        m3,
        """               /\\ rev'         = [rev EXCEPT ![v] = rev[v] + 1]""",
        """               /\\ rev'         = [rev EXCEPT ![v] = IF rev[v] <= MaxRev THEN rev[v] + 1 ELSE rev[v]]""",
        "NoRevCASGuard_rev",
    )
    specs["NoRevCASGuard"] = {
        "tla": m3,
        "cfg": base_cfg,
        "removed_guard": "rev[v] == expectedRev CAS predecessor check on UPDATE",
        "expected_invariants": ("SingleCreditPerRev",),
    }

    # Mutant 4: OvercreditDisputeClose
    m4 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_OvercreditDisputeClose", "m4_hdr")
    m4 = replace_once(
        m4,
        """               LET newBBase == bBase + (Deposit - UpperBound)
               IN /\\ bBase'              = newBBase""",
        """               LET newBBase == bBase + (Deposit - LowerBound)
               IN /\\ bBase'              = newBBase""",
        "OvercreditDisputeClose",
    )
    specs["OvercreditDisputeClose"] = {
        "tla": m4,
        "cfg": base_cfg,
        "removed_guard": "Escrow holdback (credits D - L_* instead of D - U^* immediately at t_cash in DISPUTE_CLOSE)",
        "expected_invariants": ("CloseAndEscrowConservation", "ZeroOverdraft"),
    }

    # Mutant 5: DoubleResolveEscrow
    m5 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_DoubleResolveEscrow", "m5_hdr")
    m5 = replace_once(
        m5,
        """ResolveDisputeEscrow(v, q) ==
    /\\ phase[v] = "DISPUTE_ESCROW"
    /\\ q \\in LowerBound..UpperBound
    /\\ poolVersion < MaxPoolVer
    /\\ LET unlock   == UpperBound - q
           newBBase == bBase + unlock
       IN /\\ bBase'              = newBBase
          /\\ sSpent'             = MaxZero(-newBBase)
          /\\ disputeLockedTotal' = disputeLockedTotal - disputeLocked[v]""",
        """ResolveDisputeEscrow(v, q) ==
    /\\ (phase[v] = "DISPUTE_ESCROW" \\/ (phase[v] = "CLOSED" /\\ closeTranscript[v].pubGap = DisputeGap))
    /\\ q \\in LowerBound..UpperBound
    /\\ poolVersion < MaxPoolVer
    /\\ LET unlock   == UpperBound - q
           newBBase == bBase + unlock
       IN /\\ bBase'              = newBBase
          /\\ sSpent'             = MaxZero(-newBBase)
          /\\ disputeLockedTotal' = IF phase[v] = "DISPUTE_ESCROW" THEN disputeLockedTotal - disputeLocked[v] ELSE disputeLockedTotal""",
        "DoubleResolveEscrow",
    )
    specs["DoubleResolveEscrow"] = {
        "tla": m5,
        "cfg": base_cfg,
        "removed_guard": "phase[v] == DISPUTE_ESCROW terminal guard preventing double-resolution unlock",
        "expected_invariants": ("SingleCreditPerRev", "CloseAndEscrowConservation"),
    }

    # Mutant 6: LeakingCloseResidual
    m6 = replace_once(base_tla, "MODULE PoolDisputeLifecycle", "MODULE PoolDisputeLifecycle_LeakingCloseResidual", "m6_hdr")
    m6 = replace_once(
        m6,
        """                                              pubGap     |-> 0,
                                              leaksR     |-> FALSE]]""",
        """                                              pubGap     |-> 0,
                                              leaksR     |-> TRUE]]""",
        "LeakingCloseResidual_fast",
    )
    m6 = replace_once(
        m6,
        """                                                 pubGap     |-> DisputeGap,
                                                 leaksR     |-> FALSE]]""",
        """                                                 pubGap     |-> DisputeGap,
                                                 leaksR     |-> TRUE]]""",
        "LeakingCloseResidual_dispute",
    )
    specs["LeakingCloseResidual"] = {
        "tla": m6,
        "cfg": base_cfg,
        "removed_guard": "refundWire === 0 Zero-Residual-Leak guard on Fast-Close and Provisional Dispute Close",
        "expected_invariants": ("ZeroResidualLeak",),
    }

    for name, info in specs.items():
        (here / f"PoolDisputeLifecycle_{name}.tla").write_text(info["tla"], encoding="utf-8")
        (here / f"PoolDisputeLifecycle_{name}.cfg").write_text(info["cfg"], encoding="utf-8")

    return specs


def run_tlc(here: Path, module_name: str, out_txt: Path) -> dict:
    meta_dir = here / f"states_{module_name}"
    if meta_dir.exists():
        shutil.rmtree(meta_dir)
    cmd = [
        "java",
        "-XX:+UseParallelGC",
        "-jar",
        str(TLC_JAR),
        "-deadlock",
        "-workers",
        "4",
        "-metadir",
        str(meta_dir),
        "-config",
        f"{module_name}.cfg",
        f"{module_name}.tla",
    ]
    res = subprocess.run(cmd, cwd=str(here), capture_output=True, text=True)
    combined = res.stdout + ("\n" + res.stderr if res.stderr else "")
    out_txt.write_text(combined, encoding="utf-8")
    shutil.rmtree(meta_dir, ignore_errors=True)
    return parse_tlc(out_txt)


def main():
    here = Path(__file__).resolve().parent
    mutant_specs = build_mutants(here)

    safe_out = here / "tlc_v6_safe_output.txt"
    if "--rerun-safe" in sys.argv[1:] or not safe_out.exists():
        print("Running live TLC on safe PoolDisputeLifecycle.tla...", flush=True)
        tlc_safe = run_tlc(here, "PoolDisputeLifecycle", safe_out)
    else:
        tlc_safe = parse_tlc(safe_out)

    print("Running live TLC on 6 injected negative mutants...", flush=True)
    tlc_mutants = {}
    for name in mutant_specs:
        out_txt = here / f"tlc_v6_mutant_{name.lower()}_output.txt"
        tlc_mutants[name] = run_tlc(here, f"PoolDisputeLifecycle_{name}", out_txt)
        print(
            f"  TLC mutant {name:26s}: no_error={tlc_mutants[name]['no_error']} "
            f"violated={tlc_mutants[name]['violated_invariant']}",
            flush=True,
        )

    print("Running standalone Python explicit-state BFS on safe model + 6 mutants...", flush=True)
    safe_bfs = run_bfs(None)
    print(
        f"  Python BFS safe: passed={safe_bfs['passed']} distinct={safe_bfs['distinct_states']} "
        f"generated={safe_bfs['generated_states']} depth={safe_bfs['max_depth']} ({safe_bfs['elapsed_s']}s)",
        flush=True,
    )

    bfs_mutants = {}
    for name in mutant_specs:
        bfs_mutants[name] = run_bfs(name)
        print(
            f"  Python BFS mutant {name:20s}: passed={bfs_mutants[name]['passed']} "
            f"viol={bfs_mutants[name]['first_violation']}",
            flush=True,
        )

    exact_parity = (
        tlc_safe["no_error"]
        and safe_bfs["passed"]
        and tlc_safe["distinct_states"] == safe_bfs["distinct_states"]
        and tlc_safe["generated_states"] == safe_bfs["generated_states"]
        and tlc_safe["depth"] == safe_bfs["max_depth"]
    )

    mutants_report = {}
    caught_count = 0
    for name, info in mutant_specs.items():
        tm = tlc_mutants[name]
        bm = bfs_mutants[name]
        tlc_caught = (not tm["no_error"]) and (tm["violated_invariant"] in info["expected_invariants"])
        bfs_caught = (not bm["passed"]) and any(
            inv in info["expected_invariants"] for inv in bm["first_violation"]["invariants"]
        )
        if tlc_caught and bfs_caught:
            caught_count += 1
        mutants_report[name] = {
            "tla": str(here / f"PoolDisputeLifecycle_{name}.tla"),
            "cfg": str(here / f"PoolDisputeLifecycle_{name}.cfg"),
            "tlc_output": str(here / f"tlc_v6_mutant_{name.lower()}_output.txt"),
            "removed_guard": info["removed_guard"],
            "expected_invariants": list(info["expected_invariants"]),
            "tlc": tm,
            "python_bfs": bm,
            "caught_by_both": tlc_caught and bfs_caught,
        }

    all_reach = all(safe_bfs["reachability_witnesses"].values())
    status = "PASS" if (exact_parity and caught_count == len(mutant_specs) and all_reach) else "FAIL"

    mapping = {
        "schema": "perc.unified.tla_ledger_mapping.v1",
        "status": status,
        "unified_pool_dispute_lifecycle_model": {
            "spec_path": str(here / "PoolDisputeLifecycle.tla"),
            "cfg_path": str(here / "PoolDisputeLifecycle.cfg"),
            "tlc_safe_output": str(safe_out),
            "constants": {
                "NumVehicles": NUM_VEHICLES,
                "NumWorkers": NUM_WORKERS,
                "InitB0": INIT_B0,
                "Deposit": DEPOSIT,
                "ExactToll": EXACT_TOLL,
                "LowerBound": LOWER_BOUND,
                "UpperBound": UPPER_BOUND,
                "DisputeGap": DISPUTE_GAP,
                "MaxRev": MAX_REV,
            },
            "tlc_safe": tlc_safe,
            "python_bfs_safe": safe_bfs,
            "tlc_vs_bfs_exact_parity": exact_parity,
            "all_reachability_witnesses_hit": all_reach,
            "mutants_caught": caught_count,
            "mutants_total": len(mutant_specs),
            "negative_mutants": mutants_report,
        },
        "one_to_one_ledger_to_tla_mapping": [
            {
                "sqlite_rust_field": "accounts.pool_version / accounts.spend_seq",
                "tla_variable": "poolVersion, spendSeq",
                "enforcing_actions": ["EnrollBaseSolvent", "CommitWorker(ARRIVE_SHORTFALL|UPDATE|FAST_CLOSE|DISPUTE_CLOSE)", "ResolveDisputeEscrow", "ExpireDisputeEscrow", "TimeoutSession"],
                "protected_invariants": ["NoStaleShortfallSpend", "ZeroOverdraft"],
                "notes": "Monotonically bumped inside BEGIN IMMEDIATE; shortfall arrivals CAS-check (expectedPoolVersion, expectedSpendSeq).",
            },
            {
                "sqlite_rust_field": "accounts.b_base / accounts.s_spent",
                "tla_variable": "bBase, sSpent",
                "enforcing_actions": ["EnrollBaseSolvent", "CommitWorker(ARRIVE_SHORTFALL|FAST_CLOSE|DISPUTE_CLOSE)", "ResolveDisputeEscrow", "TimeoutSession"],
                "protected_invariants": ["ZeroOverdraft", "CloseAndEscrowConservation"],
                "notes": "B_base = funded - sum_closed Q - sum_escrow (L_* + gap) - sum_active D. Immediately credits D - Q (fast close) or D - U^* (provisional dispute close) at t_cash, and U^* - Q_true at t_resolve.",
            },
            {
                "sqlite_rust_field": "accounts.dispute_locked_total / sessions.dispute_locked",
                "tla_variable": "disputeLockedTotal, disputeLocked[v]",
                "enforcing_actions": ["CommitWorker(DISPUTE_CLOSE)", "ResolveDisputeEscrow", "ExpireDisputeEscrow"],
                "protected_invariants": ["CloseAndEscrowConservation", "ZeroOverdraft"],
                "notes": "Holds disputed interval U^* - L_* in DISPUTE_ESCROW so operator has 0 uncovered risk while undisputed D - U^* is spendable immediately at t_cash.",
            },
            {
                "sqlite_rust_field": "accounts.(pool_cx, pool_cy) / sessions.(comm_x, comm_y)",
                "tla_variable": "cPool, sessionComm[v]",
                "enforcing_actions": ["CommitWorker(UPDATE|FAST_CLOSE|DISPUTE_CLOSE)", "TimeoutSession"],
                "protected_invariants": ["ZeroOverdraft", "CloseAndEscrowConservation"],
                "notes": "Homomorphic BabyJubJub Pedersen sum over ACTIVE sessions only; C_{R,v} is retired on FAST_CLOSE, DISPUTE_CLOSE, or TIMEOUT.",
            },
            {
                "sqlite_rust_field": "sessions.phase (ACTIVE -> CLOSED | ACTIVE -> DISPUTE_ESCROW -> CLOSED | ACTIVE -> TIMEOUT)",
                "tla_variable": "phase[v], resolveCount[v]",
                "enforcing_actions": ["CommitWorker(FAST_CLOSE|DISPUTE_CLOSE)", "ResolveDisputeEscrow", "ExpireDisputeEscrow", "TimeoutSession"],
                "protected_invariants": ["SingleCreditPerRev", "CloseAndEscrowConservation"],
                "notes": "Strict phase CAS prevents double close, update after close, and double dispute resolution.",
            },
            {
                "sqlite_rust_field": "refund_wire == 0 guard on admit_zero_residual_fast_close & admit_provisional_dispute_close",
                "tla_variable": "closeTranscript[v].leaksR",
                "enforcing_actions": ["CommitWorker(FAST_CLOSE|DISPUTE_CLOSE)"],
                "protected_invariants": ["ZeroResidualLeak", "CloseAndEscrowConservation"],
                "notes": "Emits ONLY (sid, Q_i, 0, tx_hash, pool_ver') or (sid, L_*, dispute_gap, tx_hash, pool_ver') with zero leakage of hidden R_i.",
            },
        ],
        "explicit_model_boundaries": {
            "bounded_state_space": f"Bounded fleet (NumVehicles={NUM_VEHICLES}, NumWorkers={NUM_WORKERS}, InitB0={INIT_B0}, Deposit={DEPOSIT}, ExactToll={EXACT_TOLL}, LowerBound={LOWER_BOUND}, UpperBound={UPPER_BOUND}, MaxRev={MAX_REV}). Bounded model checking verifies protocol-logic & race safety within bounds, not an unbounded implementation refinement proof.",
            "cryptographic_abstraction": "Groth16 knowledge soundness (enforcing 0 <= R_v <= D - U^* and R_pool >= sigma), BabyJubJub Pedersen hiding/binding, Poseidon collision resistance, and Ed25519 signature unforgeability on missing-slot dispute resolutions are assumed action guards, not proved by TLC.",
            "storage_abstraction": "SQLite WAL BEGIN IMMEDIATE serialization and single-query tear-free snapshot isolation are assumed atomic in TLC and separately tested in Rust multi-threaded unit tests.",
        },
        "artifact_sha256": {
            p.name: sha256_file(p)
            for p in sorted(here.glob("*"))
            if p.is_file() and p.name != "tla_v6_ledger_mapping.json"
        },
    }

    out_path = here / "tla_v6_ledger_mapping.json"
    out_path.write_text(json.dumps(mapping, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": status,
                "exact_parity": exact_parity,
                "tlc_distinct": tlc_safe["distinct_states"],
                "tlc_generated": tlc_safe["generated_states"],
                "tlc_depth": tlc_safe["depth"],
                "bfs_distinct": safe_bfs["distinct_states"],
                "bfs_generated": safe_bfs["generated_states"],
                "bfs_depth": safe_bfs["max_depth"],
                "mutants_caught": f"{caught_count}/{len(mutant_specs)}",
                "reachability_witnesses": safe_bfs["reachability_witnesses"],
            },
            indent=2,
        )
    )
    assert status == "PASS", "unified TLA+/BFS verification failed!"



def run_cleanroom_bfs_only() -> int:
    safe = run_bfs(mutant=None)
    assert safe["passed"] is True, f"Safe BFS failed: {safe}"
    assert safe["distinct_states"] == 947921, f"Distinct mismatch: {safe['distinct_states']}"
    assert safe["generated_states"] == 2958424, f"Generated mismatch: {safe['generated_states']}"
    assert safe["max_depth"] == 22, f"Depth mismatch: {safe['max_depth']}"
    assert all(safe["reachability_witnesses"].values()), f"Reachability fail: {safe['reachability_witnesses']}"
    mutants = [
        "NoPoolVersionGuard",
        "NoDecommitClose",
        "NoRevCASGuard",
        "OvercreditDisputeClose",
        "DoubleResolveEscrow",
        "LeakingCloseResidual",
    ]
    for m in mutants:
        res = run_bfs(mutant=m)
        assert res["passed"] is False and res["first_violation"] is not None, f"Mutant {m} not caught!"
    print(f"PASS [5/6-tla-pool]: PoolDisputeLifecycle BFS verified (distinct=947,921, generated=2,958,424, depth=22, 0 violations, 6/6 mutants caught, elapsed={safe['elapsed_s']:.2f}s)")
    return 0


if __name__ == "__main__":
    if "--bfs-only" in sys.argv:
        raise SystemExit(run_cleanroom_bfs_only())
    main()
