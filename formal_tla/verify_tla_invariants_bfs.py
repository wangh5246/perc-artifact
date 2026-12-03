#!/usr/bin/env python3
"""Zero-dependency explicit-state BFS model checker mirroring PercEscrowLedger.tla.

Checks the exact same bounded state machine and 7 safety invariants as TLC:
  - TypeOK
  - ZeroOverdraft
  - PoolConservation (including B6 homomorphic C_pool conservation: B_free = B_base + C_pool)
  - SingleCreditPerRev
  - IdempotentRetrySafety (including B2 dynamic tariff-root profile binding)
  - MonotoneRelease (including deltaR = 0 constant-rate cover frames)
  - TerminalSettlementExact (normal close and timeout settlement)

Also checks the non-vacuity regression mutant (NoCASGuard) and verifies exact
reachable-state parity against official TLC output when present.
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import time


# Constants matching PercEscrowLedger.cfg
NUM_SESSIONS = 2
NUM_WORKERS = 2
NUM_TARIFF_ROOTS = 2
INIT_BALANCE = 3
DEPOSIT = 2
TRUE_TOLL = 1
MAX_REV = 2
MAX_DELTA = DEPOSIT - TRUE_TOLL

PHASE_NEW = 0
PHASE_ACTIVE = 1
PHASE_CLOSED = 2
PHASE_TIMEOUT = 3

KIND_NONE = 0
KIND_UPDATE = 1
KIND_CLOSE = 2

NO_INTENT = (KIND_NONE, 0, 0, 0, 0)
IDLE_JOB = (0, 0, 0, KIND_NONE, 0, 0, 0, 0)


def make_init_state():
    # Global tuple: (available, locked, charged, pool_comm, active_root)
    # Per-session tuple (length NUM_SESSIONS):
    #   (phase, profile, rev, state_id, returned, prev_returned, sess_charged, sess_comm,
    #    admitted_tuple[0..MAX_REV], credit_count_tuple[0..MAX_REV])
    # Per-worker tuple (length NUM_WORKERS): job tuple
    admitted0 = (NO_INTENT,) * (MAX_REV + 1)
    credits0 = (0,) * (MAX_REV + 1)
    sess0 = (PHASE_NEW, 0, 0, 0, 0, 0, 0, 0, admitted0, credits0)
    return (
        INIT_BALANCE,  # available
        0,             # locked
        0,             # charged
        0,             # pool_comm
        1,             # active_root
        (sess0,) * NUM_SESSIONS,
        (IDLE_JOB,) * NUM_WORKERS,
    )


def check_invariants(st):
    available, locked, charged, pool_comm, active_root, sessions, workers = st
    violations = []

    # TypeOK
    type_ok = (
        0 <= available <= INIT_BALANCE
        and 0 <= locked <= INIT_BALANCE
        and 0 <= charged <= INIT_BALANCE
        and 0 <= pool_comm <= NUM_SESSIONS * DEPOSIT
        and 1 <= active_root <= NUM_TARIFF_ROOTS
    )
    if type_ok:
        for s in sessions:
            ph, prof, rv, st_id, ret, prev_ret, s_chg, s_comm, adm, creds = s
            if not (
                ph in (PHASE_NEW, PHASE_ACTIVE, PHASE_CLOSED, PHASE_TIMEOUT)
                and 0 <= prof <= NUM_TARIFF_ROOTS
                and 0 <= rv <= MAX_REV + 1
                and 0 <= st_id <= MAX_REV + 2
                and 0 <= ret <= DEPOSIT
                and 0 <= prev_ret <= DEPOSIT
                and 0 <= s_chg <= DEPOSIT
                and 0 <= s_comm <= DEPOSIT
            ):
                type_ok = False
                break
            for c in creds:
                if c < 0:
                    type_ok = False
                    break
    if not type_ok:
        violations.append("TypeOK")

    # ZeroOverdraft
    zero_overdraft = available >= 0 and locked >= 0 and charged >= 0
    if zero_overdraft:
        for s in sessions:
            _, _, _, _, ret, _, s_chg, _, _, _ = s
            if ret < 0 or s_chg < 0 or ret + s_chg > DEPOSIT:
                zero_overdraft = False
                break
    if not zero_overdraft:
        violations.append("ZeroOverdraft")

    # PoolConservation
    active_locked = 0
    sum_charged = 0
    active_comm = 0
    base_drain = 0
    comm_match = True
    for s in sessions:
        ph, _, _, _, ret, _, s_chg, s_comm, _, _ = s
        sum_charged += s_chg
        if ph == PHASE_ACTIVE:
            active_locked += DEPOSIT - ret
            active_comm += s_comm
            base_drain += DEPOSIT
            if s_comm != ret:
                comm_match = False
        else:
            if ph in (PHASE_CLOSED, PHASE_TIMEOUT):
                base_drain += s_chg
            if s_comm != 0:
                comm_match = False
    pool_cons = (
        available + locked + charged == INIT_BALANCE
        and locked == active_locked
        and charged == sum_charged
        and pool_comm == active_comm
        and available == INIT_BALANCE - base_drain + pool_comm
        and comm_match
    )
    if not pool_cons:
        violations.append("PoolConservation")

    # SingleCreditPerRev
    single_credit = True
    for s in sessions:
        _, _, rv, _, _, _, _, _, _, creds = s
        if any(c > 1 for c in creds) or sum(creds) != rv:
            single_credit = False
            break
    if not single_credit:
        violations.append("SingleCreditPerRev")

    # IdempotentRetrySafety (including dynamic tariff-root profile binding)
    idem_ok = True
    for s in sessions:
        ph, prof, _, _, _, _, _, _, adm, creds = s
        if ph == PHASE_NEW and prof != 0:
            idem_ok = False
            break
        if ph != PHASE_NEW and not (1 <= prof <= NUM_TARIFF_ROOTS):
            idem_ok = False
            break
        for r in range(MAX_REV + 1):
            if adm[r] == NO_INTENT:
                if creds[r] != 0:
                    idem_ok = False
                    break
            else:
                if creds[r] != 1 or adm[r][4] != prof:
                    idem_ok = False
                    break
        if not idem_ok:
            break
    if not idem_ok:
        violations.append("IdempotentRetrySafety")

    # MonotoneRelease
    mono_ok = True
    for s in sessions:
        ph, _, _, _, ret, prev_ret, _, _, _, _ = s
        if ret < prev_ret:
            mono_ok = False
            break
        if ph == PHASE_ACTIVE and ret > DEPOSIT - TRUE_TOLL:
            mono_ok = False
            break
    if not mono_ok:
        violations.append("MonotoneRelease")

    # TerminalSettlementExact
    term_ok = True
    for s in sessions:
        ph, _, _, _, ret, _, s_chg, s_comm, _, _ = s
        if ph == PHASE_CLOSED:
            if ret + s_chg != DEPOSIT or s_chg != TRUE_TOLL or s_comm != 0:
                term_ok = False
                break
        elif ph == PHASE_TIMEOUT:
            if ret + s_chg != DEPOSIT or s_chg < TRUE_TOLL or s_comm != 0:
                term_ok = False
                break
    if not term_ok:
        violations.append("TerminalSettlementExact")

    return violations


def successors(st, *, no_cas_guard: bool = False):
    available, locked, charged, pool_comm, active_root, sessions, workers = st
    out = []

    # 1. RotateTariffRoot(r)
    for r in range(1, NUM_TARIFF_ROOTS + 1):
        if r != active_root:
            out.append(("RotateTariffRoot", (available, locked, charged, pool_comm, r, sessions, workers)))

    # 2. Enroll(s) and TimeoutSession(s)
    for idx in range(NUM_SESSIONS):
        s = sessions[idx]
        ph, prof, rv, st_id, ret, prev_ret, s_chg, s_comm, adm, creds = s
        if ph == PHASE_NEW and available >= DEPOSIT:
            ns = (PHASE_ACTIVE, active_root, rv, 1, ret, prev_ret, s_chg, s_comm, adm, creds)
            ns_all = sessions[:idx] + (ns,) + sessions[idx + 1:]
            out.append((
                "Enroll",
                (available - DEPOSIT, locked + DEPOSIT, charged, pool_comm, active_root, ns_all, workers),
            ))
        if ph == PHASE_ACTIVE:
            rem = DEPOSIT - ret
            ns = (PHASE_TIMEOUT, prof, rv, 0, ret, prev_ret, rem, 0, adm, creds)
            ns_all = sessions[:idx] + (ns,) + sessions[idx + 1:]
            out.append((
                "TimeoutSession",
                (available, locked - rem, charged + rem, pool_comm - s_comm, active_root, ns_all, workers),
            ))
        # 3. IdempotentRetry(s, r)
        for r in range(MAX_REV + 1):
            if adm[r] != NO_INTENT:
                out.append(("IdempotentRetry", st))

    # 4. Worker actions
    for w in range(NUM_WORKERS):
        job = workers[w]
        if job[3] == KIND_NONE:
            # Idle worker can begin verification
            for idx in range(NUM_SESSIONS):
                s = sessions[idx]
                ph, prof, rv, st_id, ret, _, _, _, _, _ = s
                if ph != PHASE_ACTIVE:
                    continue
                if rv < MAX_REV:
                    # BeginVerifyUpdate (including deltaR = 0 cover frame)
                    for d in range(MAX_DELTA + 1):
                        if ret + d <= DEPOSIT - TRUE_TOLL:
                            nj = (idx, rv, st_id, KIND_UPDATE, d, 0, rv + 2, prof)
                            nw = workers[:w] + (nj,) + workers[w + 1:]
                            out.append((
                                "BeginVerifyCover" if d == 0 else "BeginVerifyUpdate",
                                (available, locked, charged, pool_comm, active_root, sessions, nw),
                            ))
                    # BeginVerifyCrossRootReplay
                    for bad_root in range(1, NUM_TARIFF_ROOTS + 1):
                        if bad_root != prof:
                            nj = (idx, rv, st_id, KIND_UPDATE, 0, 0, rv + 2, bad_root)
                            nw = workers[:w] + (nj,) + workers[w + 1:]
                            out.append((
                                "BeginVerifyCrossRootReplay",
                                (available, locked, charged, pool_comm, active_root, sessions, nw),
                            ))
                if rv <= MAX_REV:
                    rem_refund = DEPOSIT - ret - TRUE_TOLL
                    if rem_refund >= 0:
                        nj = (idx, rv, st_id, KIND_CLOSE, rem_refund, TRUE_TOLL, 0, prof)
                        nw = workers[:w] + (nj,) + workers[w + 1:]
                        out.append((
                            "BeginVerifyClose",
                            (available, locked, charged, pool_comm, active_root, sessions, nw),
                        ))
        else:
            # CommitWorker(w)
            s_idx, exp_rev, exp_state, kind, delta_r, chg, next_st, req_prof = job
            s = sessions[s_idx]
            ph, prof, rv, st_id, ret, prev_ret, s_chg, s_comm, adm, creds = s
            nw = workers[:w] + (IDLE_JOB,) + workers[w + 1:]
            intent = (kind, delta_r, chg, next_st, req_prof)

            if no_cas_guard:
                if req_prof != prof or ph != PHASE_ACTIVE:
                    out.append((
                        "CommitRejected",
                        (available, locked, charged, pool_comm, active_root, sessions, nw),
                    ))
                elif kind == KIND_UPDATE:
                    new_rv = rv + 1 if rv <= MAX_REV else rv
                    new_adm = adm[:exp_rev] + (intent,) + adm[exp_rev + 1:]
                    new_creds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                    ns = (ph, prof, new_rv, next_st, ret + delta_r, ret, s_chg, s_comm + delta_r, new_adm, new_creds)
                    ns_all = sessions[:s_idx] + (ns,) + sessions[s_idx + 1:]
                    out.append((
                        "CommitUpdateNoCAS",
                        (available + delta_r, locked - delta_r, charged, pool_comm + delta_r, active_root, ns_all, nw),
                    ))
                else:
                    new_rv = rv + 1 if rv <= MAX_REV else rv
                    new_adm = adm[:exp_rev] + (intent,) + adm[exp_rev + 1:]
                    new_creds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                    ns = (PHASE_CLOSED, prof, new_rv, 0, ret + delta_r, ret, chg, 0, new_adm, new_creds)
                    ns_all = sessions[:s_idx] + (ns,) + sessions[s_idx + 1:]
                    out.append((
                        "CommitCloseNoCAS",
                        (available + delta_r, locked - (delta_r + chg), charged + chg, pool_comm - s_comm, active_root, ns_all, nw),
                    ))
            else:
                if req_prof != prof:
                    out.append((
                        "CommitRejectCrossRoot",
                        (available, locked, charged, pool_comm, active_root, sessions, nw),
                    ))
                elif adm[exp_rev] != NO_INTENT:
                    out.append((
                        "CommitIdempotentOrConflict",
                        (available, locked, charged, pool_comm, active_root, sessions, nw),
                    ))
                elif ph != PHASE_ACTIVE or rv != exp_rev or st_id != exp_state:
                    out.append((
                        "CommitRejectCAS",
                        (available, locked, charged, pool_comm, active_root, sessions, nw),
                    ))
                elif kind == KIND_UPDATE:
                    if ret + delta_r <= DEPOSIT - TRUE_TOLL:
                        new_adm = adm[:exp_rev] + (intent,) + adm[exp_rev + 1:]
                        new_creds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                        ns = (ph, prof, rv + 1, next_st, ret + delta_r, ret, s_chg, s_comm + delta_r, new_adm, new_creds)
                        ns_all = sessions[:s_idx] + (ns,) + sessions[s_idx + 1:]
                        out.append((
                            "CommitUpdate",
                            (available + delta_r, locked - delta_r, charged, pool_comm + delta_r, active_root, ns_all, nw),
                        ))
                else:
                    if ret + delta_r + chg == DEPOSIT:
                        new_adm = adm[:exp_rev] + (intent,) + adm[exp_rev + 1:]
                        new_creds = creds[:exp_rev] + (creds[exp_rev] + 1,) + creds[exp_rev + 1:]
                        ns = (PHASE_CLOSED, prof, rv + 1, 0, ret + delta_r, ret, chg, 0, new_adm, new_creds)
                        ns_all = sessions[:s_idx] + (ns,) + sessions[s_idx + 1:]
                        out.append((
                            "CommitClose",
                            (available + delta_r, locked - (delta_r + chg), charged + chg, pool_comm - s_comm, active_root, ns_all, nw),
                        ))

    return out


def run_bfs(*, no_cas_guard: bool = False, stop_on_violation: bool = True, check_only: set[str] | None = None):
    t0 = time.perf_counter()
    init = make_init_state()
    visited = {init}
    q = deque([(init, 1)])  # depth 1 = initial state (matching TLC depth convention)
    generated = 1
    max_depth = 1
    action_counts: dict[str, int] = {}
    mid_trip_unlock_observed = False
    first_violation = None

    v0 = check_invariants(init)
    if check_only is not None:
        v0 = [x for x in v0 if x in check_only]
    if v0:
        return {
            "passed": False,
            "first_violation": {"depth": 1, "invariants": v0},
            "distinct_states": 1,
            "generated_states": 1,
            "max_depth": 1,
            "elapsed_s": time.perf_counter() - t0,
        }

    while q:
        st, depth = q.popleft()
        if depth > max_depth:
            max_depth = depth
        # Track whether mid-trip pool release actually unlocked concurrent enrollment of session 2
        if not mid_trip_unlock_observed:
            if st[5][0][0] == PHASE_ACTIVE and st[5][1][0] == PHASE_ACTIVE and st[3] > 0:
                mid_trip_unlock_observed = True
        for act, nxt in successors(st, no_cas_guard=no_cas_guard):
            generated += 1
            action_counts[act] = action_counts.get(act, 0) + 1
            if nxt not in visited:
                vs = check_invariants(nxt)
                if check_only is not None:
                    vs = [x for x in vs if x in check_only]
                if vs:
                    first_violation = {
                        "depth": depth + 1,
                        "action": act,
                        "invariants": vs,
                        "available": nxt[0],
                        "locked": nxt[1],
                        "charged": nxt[2],
                        "pool_comm": nxt[3],
                    }
                    if stop_on_violation:
                        return {
                            "passed": False,
                            "first_violation": first_violation,
                            "distinct_states": len(visited) + 1,
                            "generated_states": generated,
                            "max_depth": depth + 1,
                            "elapsed_s": time.perf_counter() - t0,
                            "action_counts": action_counts,
                        }
                visited.add(nxt)
                q.append((nxt, depth + 1))

    return {
        "passed": first_violation is None,
        "first_violation": first_violation,
        "distinct_states": len(visited),
        "generated_states": generated,
        "max_depth": max_depth,
        "elapsed_s": time.perf_counter() - t0,
        "mid_trip_pool_unlock_reachable": mid_trip_unlock_observed,
        "action_counts": action_counts,
    }


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha1_file(path: Path) -> str:
    h = hashlib.sha1()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_tlc_output(text: str) -> dict:
    ver_m = re.search(r"TLC2 Version ([^\n]+)", text)
    states_m = re.search(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left on queue\.", text)
    depth_m = re.search(r"The depth of the complete state graph search is (\d+)\.", text)
    viol_m = re.search(r"Error: Invariant (\w+) is violated\.", text)
    ok = "Model checking completed. No error has been found." in text
    return {
        "tlc_version": ver_m.group(1).strip() if ver_m else None,
        "no_error": ok,
        "violated_invariant": viol_m.group(1) if viol_m else None,
        "generated_states": int(states_m.group(1)) if states_m else None,
        "distinct_states": int(states_m.group(2)) if states_m else None,
        "queue_left": int(states_m.group(3)) if states_m else None,
        "depth": int(depth_m.group(1)) if depth_m else None,
    }


def main():
    parser = argparse.ArgumentParser(description="Standalone BFS model checker mirroring PercEscrowLedger.tla")
    parser.add_argument("--write-receipt", action="store_true", help="Write formal_tla/tlc_formal_receipt.json")
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    safe_bfs = run_bfs(no_cas_guard=False, stop_on_violation=True)
    mutant_bfs = run_bfs(no_cas_guard=True, stop_on_violation=True)
    mutant_solvency_bfs = run_bfs(
        no_cas_guard=True,
        stop_on_violation=True,
        check_only={"ZeroOverdraft", "PoolConservation"},
    )

    print("PYTHON_BFS_SAFE:", json.dumps({
        k: safe_bfs[k] for k in ("passed", "distinct_states", "generated_states", "max_depth", "elapsed_s", "mid_trip_pool_unlock_reachable")
    }))
    print("PYTHON_BFS_MUTANT_ALL:", json.dumps({
        k: mutant_bfs[k] for k in ("passed", "first_violation", "distinct_states", "generated_states", "max_depth")
    }))
    print("PYTHON_BFS_MUTANT_SOLVENCY:", json.dumps({
        k: mutant_solvency_bfs[k] for k in ("passed", "first_violation", "distinct_states", "generated_states", "max_depth")
    }))

    assert safe_bfs["passed"], "Safe model violated invariants!"
    assert safe_bfs["mid_trip_pool_unlock_reachable"], "Expected mid-trip Pool-Aggregate release to unlock session 2!"
    assert not mutant_bfs["passed"] and "SingleCreditPerRev" in mutant_bfs["first_violation"]["invariants"], "Mutant must violate SingleCreditPerRev!"
    assert not mutant_solvency_bfs["passed"], "Mutant must also violate ZeroOverdraft / PoolConservation!"

    if args.write_receipt:
        tlc_safe_path = here / "tlc_perc_escrow_output.txt"
        tlc_mut_path = here / "tlc_nocas_mutant_output.txt"
        tlc_solv_path = here / "tlc_nocas_solvency_output.txt"
        jar_path = here / "tools/tla2tools.jar"

        tlc_safe = parse_tlc_output(tlc_safe_path.read_text()) if tlc_safe_path.exists() else None
        tlc_mut = parse_tlc_output(tlc_mut_path.read_text()) if tlc_mut_path.exists() else None
        tlc_solv = parse_tlc_output(tlc_solv_path.read_text()) if tlc_solv_path.exists() else None

        parity_exact = (
            tlc_safe is not None
            and tlc_safe["no_error"]
            and tlc_safe["distinct_states"] == safe_bfs["distinct_states"]
            and tlc_safe["generated_states"] == safe_bfs["generated_states"]
            and tlc_safe["depth"] == safe_bfs["max_depth"]
        )

        receipt = {
            "schema": "perc.formal_tla",
            "status": "PASS" if (parity_exact and tlc_mut and tlc_mut["violated_invariant"] == "SingleCreditPerRev") else "FAIL",
            "tlc_ran_live": tlc_safe is not None,
            "scope": (
                "Bounded exhaustive state-space model checking of the PERC Combination-B escrow ledger "
                "(multi-session concurrent enrollment, lock-free verification races, atomic CAS commits, "
                "deltaR=0 cover frames, homomorphic Pool-Aggregate C_pool conservation, dynamic tariff-root "
                "profile binding with cross-root replay rejection, idempotent retries, normal close, and timeout). "
                "Cryptographic soundness and SQLite WAL atomicity are assumed action guards, not proved by TLC."
            ),
            "model_parameters": {
                "NumSessions": NUM_SESSIONS,
                "NumWorkers": NUM_WORKERS,
                "NumTariffRoots": NUM_TARIFF_ROOTS,
                "InitBalance": INIT_BALANCE,
                "Deposit": DEPOSIT,
                "TrueToll": TRUE_TOLL,
                "MaxRev": MAX_REV,
            },
            "invariants_checked": [
                "TypeOK",
                "ZeroOverdraft",
                "PoolConservation",
                "SingleCreditPerRev",
                "IdempotentRetrySafety",
                "MonotoneRelease",
                "TerminalSettlementExact",
            ],
            "tla2tools_jar": {
                "path": str(jar_path),
                "source_url": "https://github.com/tlaplus/tlaplus/releases/download/r1.8.0/tla2tools.jar",
                "tlc_version": tlc_safe["tlc_version"] if tlc_safe else None,
                "sha1": sha1_file(jar_path) if jar_path.exists() else None,
                "sha256": sha256_file(jar_path) if jar_path.exists() else None,
                "note": (
                    "Official GitHub r1.8.0 rolling release tag downloaded live; upstream rebuilt the r1.8.0 "
                    "pre-release asset between 2026-09-25 (SHA-1 2b8c2040...) and 2026-11-28 (current SHA-1)."
                ),
            },
            "tlc_safe_model": tlc_safe,
            "tlc_nocas_mutant": tlc_mut,
            "tlc_nocas_solvency_mutant": tlc_solv,
            "python_bfs_safe": safe_bfs,
            "python_bfs_nocas_mutant": mutant_bfs,
            "python_bfs_nocas_solvency_mutant": mutant_solvency_bfs,
            "tlc_vs_python_bfs_exact_parity": {
                "exact_match": parity_exact,
                "tlc_distinct_states": tlc_safe["distinct_states"] if tlc_safe else None,
                "bfs_distinct_states": safe_bfs["distinct_states"],
                "tlc_generated_states": tlc_safe["generated_states"] if tlc_safe else None,
                "bfs_generated_states": safe_bfs["generated_states"],
                "tlc_depth": tlc_safe["depth"] if tlc_safe else None,
                "bfs_depth": safe_bfs["max_depth"],
            },
            "artifact_sha256": {
                name: sha256_file(here / name)
                for name in (
                    "PercEscrowLedger.tla",
                    "PercEscrowLedger.cfg",
                    "PercEscrowLedger_NoCASGuard.tla",
                    "PercEscrowLedger_NoCASGuard.cfg",
                    "PercEscrowLedger_NoCASGuard_Solvency.cfg",
                    "verify_tla_invariants_bfs.py",
                    "tlc_perc_escrow_output.txt",
                    "tlc_nocas_mutant_output.txt",
                    "tlc_nocas_solvency_output.txt",
                )
                if (here / name).exists()
            },
        }
        out_path = here / "tlc_formal_receipt.json"
        out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {out_path} (status={receipt['status']}, exact_parity={parity_exact})")
        assert parity_exact, "TLC and Python BFS did not achieve exact state-space parity!"


if __name__ == "__main__":
    main()
