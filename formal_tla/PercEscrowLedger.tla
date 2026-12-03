------------------------- MODULE PercEscrowLedger -------------------------
EXTENDS Naturals, Integers, FiniteSets, TLC

\* Bounded formal model of the PERC Combination-B Escrow Ledger:
\* - Multi-session concurrent enrollment against a shared fleet pool
\* - Lock-free Groth16 proof verification races across concurrent workers
\* - Atomic (sid, rev, predecessor-state) Compare-And-Swap (CAS) commits
\* - Constant-rate deltaR = 0 cover frames alongside positive releases
\* - Homomorphic BabyJubJub Pool-Aggregate commitment conservation (C_pool)
\* - Dynamic zero-extra-wire profile = Poseidon(DOMAIN, tag, tariffRoot) binding
\*   across time-of-day tariff root rotations with cross-root replay rejection
\* - Canonical-tick idempotent retries, normal close, and timeout settlement
\*
\* Cryptographic soundness (Groth16, Poseidon, BabyJubJub binding, Ed25519)
\* and durable SQLite WAL atomicity are action guards, not proved by TLC.
\* This is exhaustive bounded model checking, not an implementation refinement proof.

CONSTANTS
    NumSessions,      \* Number of concurrent sessions (e.g., 2)
    NumWorkers,       \* Number of concurrent lock-free verifier workers (e.g., 2)
    NumTariffRoots,   \* Number of rotated time-of-day tariff roots (e.g., 2 or 3)
    InitBalance,      \* Initial fleet pool balance (e.g., 3)
    Deposit,          \* Entry worst-case hold per session (e.g., 2)
    TrueToll,         \* Actual final trip toll Q <= Deposit (e.g., 1)
    MaxRev            \* Maximum update revisions before forced close/timeout (e.g., 2)

Sessions    == 1..NumSessions
Workers     == 1..NumWorkers
TariffRoots == 1..NumTariffRoots
RevDomain   == 0..MaxRev
MaxDelta    == Deposit - TrueToll
DeltaDomain == 0..MaxDelta
\* State digest domain: 0 denotes closed/uninitialized, 1..(MaxRev+2) denotes live checkpoints
StateDomain == 0..(MaxRev + 2)

\* Helper: recursive sum of a function f over a finite set S
RECURSIVE SumOver(_, _)
SumOver(f, S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOver(f, S \ {x})

VARIABLES
    \* Fleet pool accounting + homomorphic BabyJubJub commitment accumulator
    available,        \* B_free: spendable balance (= B_base + poolComm)
    locked,           \* Total locked collateral across active sessions
    charged,          \* Total settled toll charges across closed/timed-out sessions
    poolComm,         \* Homomorphic aggregate commitment sum_{active s} C_{R,s}
    activeRoot,       \* Current time-of-day tariff root for new enrollments

    \* Per-session state
    phase,            \* s -> "NEW" | "ACTIVE" | "CLOSED" | "TIMEOUT"
    sessionProfile,   \* s -> 0 (unenrolled) or bound tariff root in TariffRoots
    rev,              \* s -> current revision in 0..(MaxRev + 1)
    state,            \* s -> current checkpoint state commitment in StateDomain
    returned,         \* s -> cumulative released escrow R_s
    prevReturned,     \* s -> previous returned value (for monotonicity invariant)
    sessionCharged,   \* s -> terminal charge Q_s
    sessionComm,      \* s -> active session Pedersen commitment value C_{R,s}

    \* Per-(session, revision) admission log and credit multiplicity tracker
    admitted,         \* s -> [r \in RevDomain |-> NoIntent or canonical intent record]
    creditCount,      \* s -> [r \in RevDomain |-> Nat] (number of ledger credits applied at (s,r))

    \* Concurrent lock-free verifier workers (hold snapshot + proof off-lock)
    workerJob         \* w -> IdleJob or in-flight verification job record

vars == <<available, locked, charged, poolComm, activeRoot,
          phase, sessionProfile, rev, state, returned, prevReturned,
          sessionCharged, sessionComm, admitted, creditCount, workerJob>>

\* Uniform record shapes (TLC requires homogeneous types for equality & set membership)
NoIntent ==
    [kind       |-> "NONE",
     deltaR     |-> 0,
     charge     |-> 0,
     nextState  |-> 0,
     reqProfile |-> 0]

IdleJob ==
    [sid           |-> 0,
     expectedRev   |-> 0,
     expectedState |-> 0,
     kind          |-> "IDLE",
     deltaR        |-> 0,
     charge        |-> 0,
     nextState     |-> 0,
     reqProfile    |-> 0]

IntentOf(job) ==
    [kind       |-> job.kind,
     deltaR     |-> job.deltaR,
     charge     |-> job.charge,
     nextState  |-> job.nextState,
     reqProfile |-> job.reqProfile]

IntentSet ==
    [kind       : {"UPDATE", "CLOSE"},
     deltaR     : 0..Deposit,
     charge     : 0..Deposit,
     nextState  : StateDomain,
     reqProfile : TariffRoots]

JobSet ==
    [sid           : Sessions,
     expectedRev   : RevDomain,
     expectedState : StateDomain,
     kind          : {"UPDATE", "CLOSE"},
     deltaR        : 0..Deposit,
     charge        : 0..Deposit,
     nextState     : StateDomain,
     reqProfile    : TariffRoots]

\* ------------------------------------------------------------------
\* Initial State
\* ------------------------------------------------------------------
Init ==
    /\ available      = InitBalance
    /\ locked         = 0
    /\ charged        = 0
    /\ poolComm       = 0
    /\ activeRoot     = 1
    /\ phase          = [s \in Sessions |-> "NEW"]
    /\ sessionProfile = [s \in Sessions |-> 0]
    /\ rev            = [s \in Sessions |-> 0]
    /\ state          = [s \in Sessions |-> 0]
    /\ returned       = [s \in Sessions |-> 0]
    /\ prevReturned   = [s \in Sessions |-> 0]
    /\ sessionCharged = [s \in Sessions |-> 0]
    /\ sessionComm    = [s \in Sessions |-> 0]
    /\ admitted       = [s \in Sessions |-> [r \in RevDomain |-> NoIntent]]
    /\ creditCount    = [s \in Sessions |-> [r \in RevDomain |-> 0]]
    /\ workerJob      = [w \in Workers  |-> IdleJob]

\* ------------------------------------------------------------------
\* Actions
\* ------------------------------------------------------------------

\* Dynamic time-of-day tariff root rotation (e.g., morning_peak -> off_peak -> night)
\* Rotating the active global root MUST NOT alter already-enrolled sessions' bound profile.
RotateTariffRoot(r) ==
    /\ r \in TariffRoots
    /\ r # activeRoot
    /\ activeRoot' = r
    /\ UNCHANGED <<available, locked, charged, poolComm,
                   phase, sessionProfile, rev, state, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount, workerJob>>

\* Multi-session enrollment: locks Deposit if B_free = B_base + poolComm >= Deposit.
\* Pins sessionProfile[s] = activeRoot (zero-extra-wire dynamic profile handle).
Enroll(s) ==
    /\ phase[s] = "NEW"
    /\ available >= Deposit
    /\ available'      = available - Deposit
    /\ locked'         = locked + Deposit
    /\ phase'          = [phase EXCEPT ![s] = "ACTIVE"]
    /\ sessionProfile' = [sessionProfile EXCEPT ![s] = activeRoot]
    /\ state'          = [state EXCEPT ![s] = 1]
    /\ UNCHANGED <<charged, poolComm, activeRoot, rev, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount, workerJob>>

\* Lock-free worker begins verifying a mid-trip update proof (including deltaR = 0 cover frames).
\* Reads session snapshot without holding the write lock, allowing concurrent races!
BeginVerifyUpdate(w, s, deltaR) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[s] = "ACTIVE"
    /\ rev[s] < MaxRev
    /\ deltaR \in DeltaDomain
    /\ returned[s] + deltaR <= Deposit - TrueToll
    /\ workerJob' = [workerJob EXCEPT ![w] =
           [sid           |-> s,
            expectedRev   |-> rev[s],
            expectedState |-> state[s],
            kind          |-> "UPDATE",
            deltaR        |-> deltaR,
            charge        |-> 0,
            nextState     |-> rev[s] + 2,
            reqProfile    |-> sessionProfile[s]]]
    /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                   phase, sessionProfile, rev, state, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount>>

\* Adversarial / misrouted worker submits a proof bound to a DIFFERENT tariff root
\* than sessionProfile[s] (tests E7 cross-root replay rejection!).
BeginVerifyCrossRootReplay(w, s, badRoot) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[s] = "ACTIVE"
    /\ rev[s] < MaxRev
    /\ badRoot \in TariffRoots
    /\ badRoot # sessionProfile[s]
    /\ workerJob' = [workerJob EXCEPT ![w] =
           [sid           |-> s,
            expectedRev   |-> rev[s],
            expectedState |-> state[s],
            kind          |-> "UPDATE",
            deltaR        |-> 0,
            charge        |-> 0,
            nextState     |-> rev[s] + 2,
            reqProfile    |-> badRoot]]
    /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                   phase, sessionProfile, rev, state, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount>>

\* Lock-free worker begins verifying a terminal close proof.
BeginVerifyClose(w, s) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[s] = "ACTIVE"
    /\ rev[s] <= MaxRev
    /\ LET remRefund == Deposit - returned[s] - TrueToll
       IN /\ remRefund >= 0
          /\ workerJob' = [workerJob EXCEPT ![w] =
                 [sid           |-> s,
                  expectedRev   |-> rev[s],
                  expectedState |-> state[s],
                  kind          |-> "CLOSE",
                  deltaR        |-> remRefund,
                  charge        |-> TrueToll,
                  nextState     |-> 0,
                  reqProfile    |-> sessionProfile[s]]]
    /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                   phase, sessionProfile, rev, state, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount>>

\* Atomic CAS write transaction for a completed lock-free proof verification.
CommitWorker(w) ==
    /\ workerJob[w].kind # "IDLE"
    /\ LET job == workerJob[w]
           s   == job.sid
           r   == job.expectedRev
           rec == admitted[s][r]
       IN
       IF job.reqProfile # sessionProfile[s] THEN
           \* Dynamic profile binding guard: reject cross-root replay with zero ledger change
           /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                          phase, sessionProfile, rev, state, returned, prevReturned,
                          sessionCharged, sessionComm, admitted, creditCount>>
       ELSE IF rec.kind # "NONE" THEN
           \* Revision already admitted: if canonical intent matches, idempotent retry returns
           \* archived receipt; if intent conflicts, reject. Either way ledger is UNCHANGED.
           /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                          phase, sessionProfile, rev, state, returned, prevReturned,
                          sessionCharged, sessionComm, admitted, creditCount>>
       ELSE IF phase[s] # "ACTIVE" \/ rev[s] # r \/ state[s] # job.expectedState THEN
           \* Atomic (sid, rev, predecessor) CAS guard failed: reject stale transition
           /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                          phase, sessionProfile, rev, state, returned, prevReturned,
                          sessionCharged, sessionComm, admitted, creditCount>>
       ELSE IF job.kind = "UPDATE" THEN
           \* Fresh CAS update commit (supports deltaR = 0 cover frames & deltaR > 0 releases)
           /\ returned[s] + job.deltaR <= Deposit - TrueToll
           /\ available'      = available + job.deltaR
           /\ locked'         = locked - job.deltaR
           /\ poolComm'       = poolComm + job.deltaR
           /\ rev'            = [rev EXCEPT ![s] = rev[s] + 1]
           /\ state'          = [state EXCEPT ![s] = job.nextState]
           /\ prevReturned'   = [prevReturned EXCEPT ![s] = returned[s]]
           /\ returned'       = [returned EXCEPT ![s] = returned[s] + job.deltaR]
           /\ sessionComm'    = [sessionComm EXCEPT ![s] = sessionComm[s] + job.deltaR]
           /\ admitted'       = [admitted EXCEPT ![s][r] = IntentOf(job)]
           /\ creditCount'    = [creditCount EXCEPT ![s][r] = creditCount[s][r] + 1]
           /\ workerJob'      = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<charged, activeRoot, phase, sessionProfile, sessionCharged>>
       ELSE
           \* Fresh CAS terminal close commit (de-commits session Pedersen accumulator from C_pool)
           /\ returned[s] + job.deltaR + job.charge = Deposit
           /\ available'      = available + job.deltaR
           /\ locked'         = locked - (job.deltaR + job.charge)
           /\ charged'        = charged + job.charge
           /\ poolComm'       = poolComm - sessionComm[s]
           /\ phase'          = [phase EXCEPT ![s] = "CLOSED"]
           /\ rev'            = [rev EXCEPT ![s] = rev[s] + 1]
           /\ state'          = [state EXCEPT ![s] = 0]
           /\ prevReturned'   = [prevReturned EXCEPT ![s] = returned[s]]
           /\ returned'       = [returned EXCEPT ![s] = returned[s] + job.deltaR]
           /\ sessionCharged' = [sessionCharged EXCEPT ![s] = job.charge]
           /\ sessionComm'    = [sessionComm EXCEPT ![s] = 0]
           /\ admitted'       = [admitted EXCEPT ![s][r] = IntentOf(job)]
           /\ creditCount'    = [creditCount EXCEPT ![s][r] = creditCount[s][r] + 1]
           /\ workerJob'      = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<activeRoot, sessionProfile>>

\* Explicit canonical-tick idempotent retry of an already admitted revision (M4(a))
IdempotentRetry(s, r) ==
    /\ r \in RevDomain
    /\ admitted[s][r].kind # "NONE"
    /\ UNCHANGED vars

\* Timeout settlement: active session misses closing deadline -> remaining lock is charged
TimeoutSession(s) ==
    /\ phase[s] = "ACTIVE"
    /\ LET rem == Deposit - returned[s]
       IN /\ locked'         = locked - rem
          /\ charged'        = charged + rem
          /\ poolComm'       = poolComm - sessionComm[s]
          /\ phase'          = [phase EXCEPT ![s] = "TIMEOUT"]
          /\ state'          = [state EXCEPT ![s] = 0]
          /\ sessionCharged' = [sessionCharged EXCEPT ![s] = rem]
          /\ sessionComm'    = [sessionComm EXCEPT ![s] = 0]
          /\ UNCHANGED <<available, activeRoot, sessionProfile, rev, returned,
                         prevReturned, admitted, creditCount, workerJob>>

\* ------------------------------------------------------------------
\* Next-State Relation & Specification
\* ------------------------------------------------------------------
Next ==
    \/ \E r \in TariffRoots : RotateTariffRoot(r)
    \/ \E s \in Sessions : Enroll(s) \/ TimeoutSession(s)
    \/ \E s \in Sessions, r \in RevDomain : IdempotentRetry(s, r)
    \/ \E w \in Workers : CommitWorker(w)
    \/ \E w \in Workers, s \in Sessions, d \in DeltaDomain : BeginVerifyUpdate(w, s, d)
    \/ \E w \in Workers, s \in Sessions, r \in TariffRoots : BeginVerifyCrossRootReplay(w, s, r)
    \/ \E w \in Workers, s \in Sessions : BeginVerifyClose(w, s)

Spec == Init /\ [][Next]_vars

\* ------------------------------------------------------------------
\* Safety Invariants
\* ------------------------------------------------------------------
TypeOK ==
    /\ available \in 0..InitBalance
    /\ locked \in 0..InitBalance
    /\ charged \in 0..InitBalance
    /\ poolComm \in 0..(NumSessions * Deposit)
    /\ activeRoot \in TariffRoots
    /\ \A s \in Sessions :
        /\ phase[s] \in {"NEW", "ACTIVE", "CLOSED", "TIMEOUT"}
        /\ sessionProfile[s] \in (0..NumTariffRoots)
        /\ rev[s] \in 0..(MaxRev + 1)
        /\ state[s] \in StateDomain
        /\ returned[s] \in 0..Deposit
        /\ prevReturned[s] \in 0..Deposit
        /\ sessionCharged[s] \in 0..Deposit
        /\ sessionComm[s] \in 0..Deposit
        /\ \A r \in RevDomain :
            /\ (admitted[s][r] = NoIntent \/ admitted[s][r] \in IntentSet)
            /\ creditCount[s][r] \in Nat
    /\ \A w \in Workers :
        (workerJob[w] = IdleJob \/ workerJob[w] \in JobSet)

\* I1: Fleet pool and every session remain strictly solvent (zero overdraft)
ZeroOverdraft ==
    /\ available >= 0
    /\ locked >= 0
    /\ charged >= 0
    /\ \A s \in Sessions :
        /\ returned[s] >= 0
        /\ sessionCharged[s] >= 0
        /\ returned[s] + sessionCharged[s] <= Deposit

\* I2: Exact accounting conservation + homomorphic BabyJubJub C_pool conservation
PoolConservation ==
    LET activeLocked == [s \in Sessions |-> IF phase[s] = "ACTIVE" THEN Deposit - returned[s] ELSE 0]
        activeComm   == [s \in Sessions |-> IF phase[s] = "ACTIVE" THEN sessionComm[s] ELSE 0]
        baseDrain    == [s \in Sessions |->
                            IF phase[s] = "ACTIVE" THEN Deposit
                            ELSE IF phase[s] \in {"CLOSED", "TIMEOUT"} THEN sessionCharged[s]
                            ELSE 0]
    IN
    /\ available + locked + charged = InitBalance
    /\ locked   = SumOver(activeLocked, Sessions)
    /\ charged  = SumOver(sessionCharged, Sessions)
    /\ poolComm = SumOver(activeComm, Sessions)
    \* Exact B6 Pool-Aggregate free-balance equation: B_free = B_base + C_pool
    /\ available = InitBalance - SumOver(baseDrain, Sessions) + poolComm
    /\ \A s \in Sessions :
        /\ (phase[s] = "ACTIVE"  => sessionComm[s] = returned[s])
        /\ (phase[s] # "ACTIVE"  => sessionComm[s] = 0)

\* I3: Each (sid, rev) is credited at most once (blocks double-credit verification races)
SingleCreditPerRev ==
    \A s \in Sessions :
        /\ \A r \in RevDomain : creditCount[s][r] <= 1
        /\ SumOver(creditCount[s], RevDomain) = rev[s]

\* I4: Idempotent retry consistency & dynamic tariff-root profile binding
IdempotentRetrySafety ==
    \A s \in Sessions :
        /\ (phase[s] = "NEW" => sessionProfile[s] = 0)
        /\ (phase[s] # "NEW" => sessionProfile[s] \in TariffRoots)
        /\ \A r \in RevDomain :
            /\ (admitted[s][r] = NoIntent) <=> (creditCount[s][r] = 0)
            /\ (admitted[s][r] # NoIntent) =>
                (/\ creditCount[s][r] = 1
                 /\ admitted[s][r].reqProfile = sessionProfile[s])

\* I5: Cumulative release is monotonically non-decreasing (supports deltaR = 0 cover frames)
MonotoneRelease ==
    \A s \in Sessions :
        /\ returned[s] >= prevReturned[s]
        /\ (phase[s] = "ACTIVE" => returned[s] <= Deposit - TrueToll)

\* I6: Terminal states (CLOSED / TIMEOUT) settle exact Deposit with zero residual lock or pool commitment
TerminalSettlementExact ==
    \A s \in Sessions :
        /\ (phase[s] = "CLOSED" =>
               /\ returned[s] + sessionCharged[s] = Deposit
               /\ sessionCharged[s] = TrueToll
               /\ sessionComm[s] = 0)
        /\ (phase[s] = "TIMEOUT" =>
               /\ returned[s] + sessionCharged[s] = Deposit
               /\ sessionCharged[s] >= TrueToll
               /\ sessionComm[s] = 0)

=============================================================================
