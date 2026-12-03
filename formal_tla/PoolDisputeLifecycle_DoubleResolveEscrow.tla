------------------------ MODULE PoolDisputeLifecycle_DoubleResolveEscrow ------------------------
EXTENDS Naturals, Integers, FiniteSets, TLC

\* PERC unified Formal Ledger Model:
\* Same-Vehicle Fault-to-Private/Dispute Clearing Lifecycle
\* - Single-proof Zero-Residual-Leak Fast-Close: ACTIVE -> CLOSED (disputeGap = 0, refundWire = 0)
\*   retires C_{R,v} from C_pool and immediately credits (D_v - Q_v) to B_base at t_cash.
\* - Single-proof Zero-Residual-Leak Provisional Dual-[L_*, U^*] Dispute Close:
\*   ACTIVE -> DISPUTE_ESCROW (disputeGap = U^* - L_* > 0, refundWire = 0)
\*   retires C_{R,v} from C_pool, settles undisputed L_* immediately, locks disputeGap in
\*   DISPUTE_ESCROW, and IMMEDIATELY credits (D_v - U^*) to B_base at t_cash (preserving
\*   B_free' = B_free + (D_v - U^* - R_v) >= B_free >= 0 even when sSpent > 0!).
\* - Dispute Escrow Resolution: DISPUTE_ESCROW -> CLOSED
\*   * ResolveDisputeEscrow(v, q): verifies signed missing-slot opening q \in [L_*, U^*]
\*     before grace deadline, unlocking (U^* - q) to B_base at t_resolve.
\*   * ExpireDisputeEscrow(v): after grace deadline, settles at worst-case U^* with 0 unlock,
\*     0 operator uncovered risk, and 0 additional deficit.
\* - Concurrent lock-free verifier workers racing on (poolVersion, spendSeq) for shortfall
\*   arrivals, with atomic CAS rejecting stale spends (stale_pool_version, byte-identical DB).
\* - Constant-rate deltaR = 0 cover frames & abnormal ACTIVE -> TIMEOUT commitment opening.
\*
\* Explicit Model Boundaries:
\*   Bounded integers & fleet size; honest atomic Charger execution (Game_solv);
\*   Groth16 soundness, BabyJubJub Pedersen hiding/binding, Ed25519 signature unforgeability,
\*   and SQLite WAL atomicity are assumed action guards, not proved by TLC.

CONSTANTS
    NumVehicles,      \* e.g. 3
    NumWorkers,       \* e.g. 2 (concurrent lock-free Groth16 verifier workers)
    InitB0,           \* e.g. 7 (initial fleet funding B_0)
    Deposit,          \* e.g. 4 (entry worst-case hold D_i)
    ExactToll,        \* e.g. 1 (exact terminal fare Q_i <= Deposit on fast close)
    LowerBound,       \* e.g. 1 (undisputed dual lower bound L_* >= 0)
    UpperBound,       \* e.g. 2 (worst-case dual upper bound U^* \in (L_*, Deposit])
    MaxRev            \* e.g. 1 (max mid-trip updates before close/timeout)

Vehicles    == 1..NumVehicles
Workers     == 1..NumWorkers
RevDomain   == 0..MaxRev
DisputeGap  == UpperBound - LowerBound
MaxDelta    == Deposit - UpperBound
DeltaDomain == 0..MaxDelta
MaxPoolVer  == NumVehicles * (MaxRev + 4)

RECURSIVE SumOver(_, _)
SumOver(f, S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOver(f, S \ {x})

MaxZero(x) == IF x > 0 THEN x ELSE 0

VARIABLES
    \* Ledger-wide public & homomorphic pool state (1-to-1 with SQLite/Rust UnifiedPoolLedger)
    bBase,              \* B_base = B_0 - sum_{closed|to} Q - sum_{escrow} (L_* + gap) - sum_{active} D
    cPool,              \* Homomorphic C_pool opening = sum_{active j} R_j
    sSpent,             \* Cumulative active shortfall draw = MaxZero(-bBase)
    disputeLockedTotal, \* Sum of dispute_locked across DISPUTE_ESCROW sessions
    poolVersion,        \* Monotonic pool version bumped on every pool-affecting commit
    spendSeq,           \* Monotonic shortfall-spend sequence number
    staleSpendCount,    \* Audit counter: MUST remain 0

    \* Per-vehicle state
    phase,              \* v -> "NEW" | "ACTIVE" | "DISPUTE_ESCROW" | "CLOSED" | "TIMEOUT"
    rev,                \* v -> revision in 0..(MaxRev + 1)
    returned,           \* v -> hidden cumulative release R_v in 0..Deposit
    sessionComm,        \* v -> active Pedersen commitment C_{R,v} (= returned[v] while ACTIVE, 0 otherwise)
    sessionCharged,     \* v -> settled charge (0 while NEW/ACTIVE, L_* while DISPUTE_ESCROW, Q_final when CLOSED/TIMEOUT)
    disputeLocked,      \* v -> locked gap (DisputeGap while DISPUTE_ESCROW, 0 otherwise)
    creditCount,        \* v -> [r \in RevDomain |-> Nat] (update/close credits applied at rev r)
    resolveCount,       \* v -> Nat (dispute escrow resolutions/expiries applied; MUST be <= 1)
    closeTranscript,    \* v -> [emitted: BOOLEAN, pubPrimary: 0..Deposit, pubGap: 0..Deposit, leaksR: BOOLEAN]

    \* Concurrent lock-free verifier workers (preparing shortfall arrivals, updates, or closes off-lock)
    workerJob           \* w -> uniform record

vars == <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq, staleSpendCount,
          phase, rev, returned, sessionComm, sessionCharged, disputeLocked,
          creditCount, resolveCount, closeTranscript, workerJob>>

IdleJob ==
    [kind                |-> "IDLE",
     vid                 |-> 0,
     expectedRev         |-> 0,
     expectedPoolVersion |-> 0,
     expectedSpendSeq    |-> 0,
     deltaR              |-> 0,
     sigma               |-> 0]

JobSet ==
    [kind                : {"ARRIVE_SHORTFALL", "UPDATE", "FAST_CLOSE", "DISPUTE_CLOSE"},
     vid                 : Vehicles,
     expectedRev         : RevDomain,
     expectedPoolVersion : 0..MaxPoolVer,
     expectedSpendSeq    : 0..NumVehicles,
     deltaR              : 0..Deposit,
     sigma               : 0..(NumVehicles * Deposit)]

InitTranscript == [emitted |-> FALSE, pubPrimary |-> 0, pubGap |-> 0, leaksR |-> FALSE]

TranscriptSet ==
    [emitted    : BOOLEAN,
     pubPrimary : 0..Deposit,
     pubGap     : 0..Deposit,
     leaksR     : BOOLEAN]

\* ------------------------------------------------------------------
\* Initial State
\* ------------------------------------------------------------------
Init ==
    /\ bBase              = InitB0
    /\ cPool              = 0
    /\ sSpent             = 0
    /\ disputeLockedTotal = 0
    /\ poolVersion        = 0
    /\ spendSeq           = 0
    /\ staleSpendCount    = 0
    /\ phase              = [v \in Vehicles |-> "NEW"]
    /\ rev                = [v \in Vehicles |-> 0]
    /\ returned           = [v \in Vehicles |-> 0]
    /\ sessionComm        = [v \in Vehicles |-> 0]
    /\ sessionCharged     = [v \in Vehicles |-> 0]
    /\ disputeLocked      = [v \in Vehicles |-> 0]
    /\ creditCount        = [v \in Vehicles |-> [r \in RevDomain |-> 0]]
    /\ resolveCount       = [v \in Vehicles |-> 0]
    /\ closeTranscript    = [v \in Vehicles |-> InitTranscript]
    /\ workerJob          = [w \in Workers  |-> IdleJob]

\* ------------------------------------------------------------------
\* Actions
\* ------------------------------------------------------------------

\* 1. Base-solvent enrollment (B_base >= Deposit): 0 shortfall proof, 0 bits leaked.
EnrollBaseSolvent(v) ==
    /\ phase[v] = "NEW"
    /\ bBase >= Deposit
    /\ poolVersion < MaxPoolVer
    /\ bBase'       = bBase - Deposit
    /\ sSpent'      = MaxZero(-(bBase - Deposit))
    /\ poolVersion' = poolVersion + 1
    /\ phase'       = [phase EXCEPT ![v] = "ACTIVE"]
    /\ UNCHANGED <<cPool, disputeLockedTotal, spendSeq, staleSpendCount, rev, returned,
                   sessionComm, sessionCharged, disputeLocked, creditCount, resolveCount,
                   closeTranscript, workerJob>>

\* 2. Lock-free worker prepares a pool_shortfall_range_b6 proof for arrival v
\*    against current snapshot (poolVersion, spendSeq) when B_base < Deposit.
BeginVerifyShortfallArrival(w, v) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[v] = "NEW"
    /\ bBase < Deposit
    /\ LET reqSigma == Deposit - bBase
       IN /\ cPool >= reqSigma
          /\ workerJob' = [workerJob EXCEPT ![w] =
                 [kind                |-> "ARRIVE_SHORTFALL",
                  vid                 |-> v,
                  expectedRev         |-> 0,
                  expectedPoolVersion |-> poolVersion,
                  expectedSpendSeq    |-> spendSeq,
                  deltaR              |-> 0,
                  sigma               |-> reqSigma]]
    /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                   staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                   disputeLocked, creditCount, resolveCount, closeTranscript>>

\* 3. Lock-free worker prepares a unified Poseidon(11) Tier-1 or Tier-2 Pool-Update proof
\*    (deltaR = 0 cover frame or deltaR > 0 release, subject to R_v + d <= D - U^*).
BeginVerifyPoolUpdate(w, v, d) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[v] = "ACTIVE"
    /\ rev[v] < MaxRev
    /\ d \in DeltaDomain
    /\ returned[v] + d <= Deposit - UpperBound
    /\ workerJob' = [workerJob EXCEPT ![w] =
           [kind                |-> "UPDATE",
            vid                 |-> v,
            expectedRev         |-> rev[v],
            expectedPoolVersion |-> 0,
            expectedSpendSeq    |-> 0,
            deltaR              |-> d,
            sigma               |-> 0]]
    /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                   staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                   disputeLocked, creditCount, resolveCount, closeTranscript>>

\* 4. Lock-free worker prepares single-proof Zero-Residual-Leak Exact Fast-Close (ACTIVE -> CLOSED).
BeginVerifyFastClose(w, v) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[v] = "ACTIVE"
    /\ rev[v] <= MaxRev
    /\ returned[v] <= Deposit - ExactToll
    /\ workerJob' = [workerJob EXCEPT ![w] =
           [kind                |-> "FAST_CLOSE",
            vid                 |-> v,
            expectedRev         |-> rev[v],
            expectedPoolVersion |-> 0,
            expectedSpendSeq    |-> 0,
            deltaR              |-> 0,
            sigma               |-> 0]]
    /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                   staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                   disputeLocked, creditCount, resolveCount, closeTranscript>>

\* 5. Lock-free worker prepares single-proof Zero-Residual-Leak Provisional Dual-[L_*,U^*]
\*    Dispute Close (ACTIVE -> DISPUTE_ESCROW).
BeginVerifyDisputeClose(w, v) ==
    /\ workerJob[w].kind = "IDLE"
    /\ phase[v] = "ACTIVE"
    /\ rev[v] <= MaxRev
    /\ returned[v] <= Deposit - UpperBound
    /\ workerJob' = [workerJob EXCEPT ![w] =
           [kind                |-> "DISPUTE_CLOSE",
            vid                 |-> v,
            expectedRev         |-> rev[v],
            expectedPoolVersion |-> 0,
            expectedSpendSeq    |-> 0,
            deltaR              |-> 0,
            sigma               |-> 0]]
    /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                   staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                   disputeLocked, creditCount, resolveCount, closeTranscript>>

\* 6. Atomic SQLite WAL CAS Commit for a completed worker verification job.
CommitWorker(w) ==
    /\ workerJob[w].kind # "IDLE"
    /\ LET job == workerJob[w]
           v   == job.vid
       IN
       IF job.kind = "ARRIVE_SHORTFALL" THEN
           IF phase[v] # "NEW"
              \/ job.expectedPoolVersion # poolVersion
              \/ job.expectedSpendSeq # spendSeq
              \/ bBase >= Deposit
              \/ poolVersion >= MaxPoolVer
              \/ spendSeq >= NumVehicles THEN
               \* Atomic stale_pool_version rejection: ledger state is BYTE-IDENTICAL!
               /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               LET newBBase == bBase - Deposit
                   newSpent == MaxZero(-newBBase)
               IN /\ job.sigma = newSpent
                  /\ cPool >= newSpent
                  /\ bBase'       = newBBase
                  /\ sSpent'      = newSpent
                  /\ poolVersion' = poolVersion + 1
                  /\ spendSeq'    = spendSeq + 1
                  /\ phase'       = [phase EXCEPT ![v] = "ACTIVE"]
                  /\ workerJob'   = [workerJob EXCEPT ![w] = IdleJob]
                  /\ UNCHANGED <<cPool, disputeLockedTotal, staleSpendCount, rev, returned,
                                 sessionComm, sessionCharged, disputeLocked, creditCount,
                                 resolveCount, closeTranscript>>
       ELSE IF job.kind = "UPDATE" THEN
           IF phase[v] # "ACTIVE" \/ rev[v] # job.expectedRev \/ poolVersion >= MaxPoolVer THEN
               /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               /\ cPool'       = cPool + job.deltaR
               /\ poolVersion' = poolVersion + 1
               /\ rev'         = [rev EXCEPT ![v] = rev[v] + 1]
               /\ returned'    = [returned EXCEPT ![v] = returned[v] + job.deltaR]
               /\ sessionComm' = [sessionComm EXCEPT ![v] = sessionComm[v] + job.deltaR]
               /\ creditCount' = [creditCount EXCEPT ![v][job.expectedRev] =
                                      creditCount[v][job.expectedRev] + 1]
               /\ workerJob'   = [workerJob EXCEPT ![w] = IdleJob]
               /\ UNCHANGED <<bBase, sSpent, disputeLockedTotal, spendSeq, staleSpendCount,
                              phase, sessionCharged, disputeLocked, resolveCount, closeTranscript>>
       ELSE IF job.kind = "FAST_CLOSE" THEN
           \* Single-proof Zero-Residual-Leak Exact Fast-Close:
           \* Retires C_{R,v} from C_pool, immediately credits (D - ExactToll) to B_base,
           \* emits ONLY (v, ExactToll, 0, tx_hash, poolVersion').
           IF phase[v] # "ACTIVE" \/ rev[v] # job.expectedRev \/ poolVersion >= MaxPoolVer THEN
               /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               LET newBBase == bBase + (Deposit - ExactToll)
               IN /\ bBase'           = newBBase
                  /\ cPool'           = cPool - sessionComm[v]
                  /\ sSpent'          = MaxZero(-newBBase)
                  /\ poolVersion'     = poolVersion + 1
                  /\ phase'           = [phase EXCEPT ![v] = "CLOSED"]
                  /\ rev'             = [rev EXCEPT ![v] = rev[v] + 1]
                  /\ sessionComm'     = [sessionComm EXCEPT ![v] = 0]
                  /\ sessionCharged'  = [sessionCharged EXCEPT ![v] = ExactToll]
                  /\ creditCount'     = [creditCount EXCEPT ![v][job.expectedRev] =
                                             creditCount[v][job.expectedRev] + 1]
                  /\ closeTranscript' = [closeTranscript EXCEPT ![v] =
                                             [emitted    |-> TRUE,
                                              pubPrimary |-> ExactToll,
                                              pubGap     |-> 0,
                                              leaksR     |-> FALSE]]
                  /\ workerJob'       = [workerJob EXCEPT ![w] = IdleJob]
                  /\ UNCHANGED <<disputeLockedTotal, spendSeq, staleSpendCount, returned,
                                 disputeLocked, resolveCount>>
       ELSE
           \* Single-proof Zero-Residual-Leak Provisional Dual-[L_*, U^*] Dispute Close:
           \* Retires C_{R,v} from C_pool, settles undisputed LowerBound, locks DisputeGap,
           \* IMMEDIATELY credits (D - UpperBound) to B_base at t_cash (preserving B_free' >= B_free >= 0!),
           \* emits ONLY (v, LowerBound, DisputeGap, tx_hash, poolVersion').
           IF phase[v] # "ACTIVE" \/ rev[v] # job.expectedRev \/ poolVersion >= MaxPoolVer THEN
               /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
               /\ UNCHANGED <<bBase, cPool, sSpent, disputeLockedTotal, poolVersion, spendSeq,
                              staleSpendCount, phase, rev, returned, sessionComm, sessionCharged,
                              disputeLocked, creditCount, resolveCount, closeTranscript>>
           ELSE
               LET newBBase == bBase + (Deposit - UpperBound)
               IN /\ bBase'              = newBBase
                  /\ cPool'              = cPool - sessionComm[v]
                  /\ sSpent'             = MaxZero(-newBBase)
                  /\ disputeLockedTotal' = disputeLockedTotal + DisputeGap
                  /\ poolVersion'        = poolVersion + 1
                  /\ phase'              = [phase EXCEPT ![v] = "DISPUTE_ESCROW"]
                  /\ rev'                = [rev EXCEPT ![v] = rev[v] + 1]
                  /\ sessionComm'        = [sessionComm EXCEPT ![v] = 0]
                  /\ sessionCharged'     = [sessionCharged EXCEPT ![v] = LowerBound]
                  /\ disputeLocked'      = [disputeLocked EXCEPT ![v] = DisputeGap]
                  /\ creditCount'        = [creditCount EXCEPT ![v][job.expectedRev] =
                                                creditCount[v][job.expectedRev] + 1]
                  /\ closeTranscript'    = [closeTranscript EXCEPT ![v] =
                                                [emitted    |-> TRUE,
                                                 pubPrimary |-> LowerBound,
                                                 pubGap     |-> DisputeGap,
                                                 leaksR     |-> FALSE]]
                  /\ workerJob'          = [workerJob EXCEPT ![w] = IdleJob]
                  /\ UNCHANGED <<spendSeq, staleSpendCount, returned, resolveCount>>

\* 7. Signed Missing-Slot Resolution before grace deadline (DISPUTE_ESCROW -> CLOSED):
\*    Verifies Q_true \in [LowerBound, UpperBound], unlocks (UpperBound - Q_true) to B_base at t_resolve.
ResolveDisputeEscrow(v, q) ==
    /\ (phase[v] = "DISPUTE_ESCROW" \/ (phase[v] = "CLOSED" /\ closeTranscript[v].pubGap = DisputeGap))
    /\ q \in LowerBound..UpperBound
    /\ poolVersion < MaxPoolVer
    /\ LET unlock   == UpperBound - q
           newBBase == bBase + unlock
       IN /\ bBase'              = newBBase
          /\ sSpent'             = MaxZero(-newBBase)
          /\ disputeLockedTotal' = IF phase[v] = "DISPUTE_ESCROW" THEN disputeLockedTotal - disputeLocked[v] ELSE disputeLockedTotal
          /\ poolVersion'        = poolVersion + 1
          /\ phase'              = [phase EXCEPT ![v] = "CLOSED"]
          /\ sessionCharged'     = [sessionCharged EXCEPT ![v] = q]
          /\ disputeLocked'      = [disputeLocked EXCEPT ![v] = 0]
          /\ resolveCount'       = [resolveCount EXCEPT ![v] = resolveCount[v] + 1]
          /\ UNCHANGED <<cPool, spendSeq, staleSpendCount, rev, returned, sessionComm,
                         creditCount, closeTranscript, workerJob>>

\* 8. Grace-Deadline Expiry of DISPUTE_ESCROW (DISPUTE_ESCROW -> CLOSED):
\*    Settles at worst-case UpperBound with 0 unlock credit, 0 additional deficit, 0 uncovered risk.
ExpireDisputeEscrow(v) ==
    /\ phase[v] = "DISPUTE_ESCROW"
    /\ poolVersion < MaxPoolVer
    /\ disputeLockedTotal' = disputeLockedTotal - disputeLocked[v]
    /\ poolVersion'        = poolVersion + 1
    /\ phase'              = [phase EXCEPT ![v] = "CLOSED"]
    /\ sessionCharged'     = [sessionCharged EXCEPT ![v] = UpperBound]
    /\ disputeLocked'      = [disputeLocked EXCEPT ![v] = 0]
    /\ resolveCount'       = [resolveCount EXCEPT ![v] = resolveCount[v] + 1]
    /\ UNCHANGED <<bBase, cPool, sSpent, spendSeq, staleSpendCount, rev, returned,
                   sessionComm, creditCount, closeTranscript, workerJob>>

\* 9. Abnormal Active Timeout Opening (ACTIVE -> TIMEOUT):
\*    Payer opens C_{R,v}; Charger charges Deposit - R_v and retires C_{R,v} with 0 overdraft.
TimeoutSession(v) ==
    /\ phase[v] = "ACTIVE"
    /\ poolVersion < MaxPoolVer
    /\ LET qTimeout == Deposit - returned[v]
           newBBase == bBase + (Deposit - qTimeout)
       IN /\ bBase'          = newBBase
          /\ cPool'          = cPool - sessionComm[v]
          /\ sSpent'         = MaxZero(-newBBase)
          /\ poolVersion'    = poolVersion + 1
          /\ phase'          = [phase EXCEPT ![v] = "TIMEOUT"]
          /\ sessionComm'    = [sessionComm EXCEPT ![v] = 0]
          /\ sessionCharged' = [sessionCharged EXCEPT ![v] = qTimeout]
          /\ UNCHANGED <<disputeLockedTotal, spendSeq, staleSpendCount, rev, returned,
                         disputeLocked, creditCount, resolveCount, closeTranscript, workerJob>>

\* ------------------------------------------------------------------
\* Next & Specification
\* ------------------------------------------------------------------
Next ==
    \/ \E v \in Vehicles :
           EnrollBaseSolvent(v) \/ ExpireDisputeEscrow(v) \/ TimeoutSession(v)
    \/ \E v \in Vehicles, q \in LowerBound..UpperBound :
           ResolveDisputeEscrow(v, q)
    \/ \E w \in Workers :
           CommitWorker(w)
    \/ \E w \in Workers, v \in Vehicles :
           BeginVerifyShortfallArrival(w, v)
        \/ BeginVerifyFastClose(w, v)
        \/ BeginVerifyDisputeClose(w, v)
    \/ \E w \in Workers, v \in Vehicles, d \in DeltaDomain :
           BeginVerifyPoolUpdate(w, v, d)

Spec == Init /\ [][Next]_vars

\* ------------------------------------------------------------------
\* Safety Invariants
\* ------------------------------------------------------------------
TypeOK ==
    /\ bBase \in (-(NumVehicles * Deposit))..(InitB0 + NumVehicles * Deposit)
    /\ cPool \in 0..(NumVehicles * Deposit)
    /\ sSpent \in 0..(NumVehicles * Deposit)
    /\ disputeLockedTotal \in 0..(NumVehicles * Deposit)
    /\ poolVersion \in 0..MaxPoolVer
    /\ spendSeq \in 0..NumVehicles
    /\ staleSpendCount \in Nat
    /\ \A v \in Vehicles :
        /\ phase[v] \in {"NEW", "ACTIVE", "DISPUTE_ESCROW", "CLOSED", "TIMEOUT"}
        /\ rev[v] \in 0..(MaxRev + 1)
        /\ returned[v] \in 0..Deposit
        /\ sessionComm[v] \in 0..Deposit
        /\ sessionCharged[v] \in 0..Deposit
        /\ disputeLocked[v] \in 0..Deposit
        /\ resolveCount[v] \in Nat
        /\ closeTranscript[v] \in TranscriptSet
        /\ \A r \in RevDomain : creditCount[v][r] \in Nat
    /\ \A w \in Workers :
        (workerJob[w] = IdleJob \/ workerJob[w] \in JobSet)

\* Invariant 1: Hard Solvency (B_free >= 0, zero overdraft, zero operator uncovered risk)
ZeroOverdraft ==
    /\ bBase + cPool >= 0
    /\ sSpent = MaxZero(-bBase)
    /\ cPool >= sSpent
    /\ \A v \in Vehicles :
        /\ returned[v] >= 0
        /\ sessionCharged[v] >= 0
        /\ disputeLocked[v] >= 0
        /\ returned[v] + sessionCharged[v] + disputeLocked[v] <= Deposit

\* Invariant 2: Single credit per (vid, rev) and at most one dispute resolution per vehicle
SingleCreditPerRev ==
    \A v \in Vehicles :
        /\ \A r \in RevDomain : creditCount[v][r] <= 1
        /\ SumOver(creditCount[v], RevDomain) = rev[v]
        /\ resolveCount[v] <= 1

\* Invariant 3: No stale shortfall arrival proof ever commits
NoStaleShortfallSpend ==
    staleSpendCount = 0

\* Invariant 4: Zero-Residual-Leak Close (no close ever publishes R_v or D_v - R_v - Q_v)
ZeroResidualLeak ==
    \A v \in Vehicles : closeTranscript[v].leaksR = FALSE

\* Invariant 5: Exact Algebraic Conservation Across ACTIVE, DISPUTE_ESCROW, CLOSED, and TIMEOUT
CloseAndEscrowConservation ==
    LET activeDeposit == [v \in Vehicles |-> IF phase[v] = "ACTIVE" THEN Deposit ELSE 0]
        escrowUpper   == [v \in Vehicles |-> IF phase[v] = "DISPUTE_ESCROW" THEN sessionCharged[v] + disputeLocked[v] ELSE 0]
        closedCharges == [v \in Vehicles |-> IF phase[v] \in {"CLOSED", "TIMEOUT"} THEN sessionCharged[v] ELSE 0]
        activeComms   == [v \in Vehicles |-> IF phase[v] = "ACTIVE" THEN sessionComm[v] ELSE 0]
        escrowLocks   == [v \in Vehicles |-> IF phase[v] = "DISPUTE_ESCROW" THEN disputeLocked[v] ELSE 0]
    IN
    /\ bBase = InitB0 - SumOver(closedCharges, Vehicles) - SumOver(escrowUpper, Vehicles) - SumOver(activeDeposit, Vehicles)
    /\ cPool = SumOver(activeComms, Vehicles)
    /\ disputeLockedTotal = SumOver(escrowLocks, Vehicles)
    /\ \A v \in Vehicles :
        /\ (phase[v] = "NEW" =>
               /\ sessionComm[v] = 0
               /\ disputeLocked[v] = 0
               /\ sessionCharged[v] = 0
               /\ resolveCount[v] = 0)
        /\ (phase[v] = "ACTIVE" =>
               /\ sessionComm[v] = returned[v]
               /\ disputeLocked[v] = 0
               /\ resolveCount[v] = 0)
        /\ (phase[v] = "DISPUTE_ESCROW" =>
               /\ sessionComm[v] = 0
               /\ sessionCharged[v] = LowerBound
               /\ disputeLocked[v] = DisputeGap
               /\ sessionCharged[v] + disputeLocked[v] = UpperBound
               /\ closeTranscript[v].emitted = TRUE
               /\ closeTranscript[v].pubPrimary = LowerBound
               /\ closeTranscript[v].pubGap = DisputeGap
               /\ resolveCount[v] = 0)
        /\ (phase[v] = "CLOSED" =>
               /\ sessionComm[v] = 0
               /\ disputeLocked[v] = 0
               /\ closeTranscript[v].emitted = TRUE
               /\ (   (closeTranscript[v].pubGap = 0
                       /\ closeTranscript[v].pubPrimary = ExactToll
                       /\ sessionCharged[v] = ExactToll
                       /\ resolveCount[v] = 0)
                   \/ (closeTranscript[v].pubGap = DisputeGap
                       /\ closeTranscript[v].pubPrimary = LowerBound
                       /\ sessionCharged[v] \in LowerBound..UpperBound
                       /\ resolveCount[v] = 1)))
        /\ (phase[v] = "TIMEOUT" =>
               /\ sessionComm[v] = 0
               /\ disputeLocked[v] = 0
               /\ sessionCharged[v] = Deposit - returned[v]
               /\ sessionCharged[v] >= UpperBound
               /\ resolveCount[v] = 0)

=============================================================================
