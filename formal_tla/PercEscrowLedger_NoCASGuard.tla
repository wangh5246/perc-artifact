-------------------- MODULE PercEscrowLedger_NoCASGuard --------------------
EXTENDS Naturals, Integers, FiniteSets, TLC

\* Non-vacuity regression mutant of PercEscrowLedger.tla:
\* Removes the atomic (sid, rev, predecessor) CAS guard and idempotent-retry
\* short-circuit from CommitWorker while keeping all other guards intact.
\* TLC MUST detect an invariant violation (SingleCreditPerRev / PoolConservation)
\* arising from two concurrent lock-free workers verifying the same (sid, rev).

CONSTANTS
    NumSessions,
    NumWorkers,
    NumTariffRoots,
    InitBalance,
    Deposit,
    TrueToll,
    MaxRev

Sessions    == 1..NumSessions
Workers     == 1..NumWorkers
TariffRoots == 1..NumTariffRoots
RevDomain   == 0..MaxRev
MaxDelta    == Deposit - TrueToll
DeltaDomain == 0..MaxDelta
StateDomain == 0..(MaxRev + 2)

RECURSIVE SumOver(_, _)
SumOver(f, S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \in S : TRUE
         IN f[x] + SumOver(f, S \ {x})

VARIABLES
    available, locked, charged, poolComm, activeRoot,
    phase, sessionProfile, rev, state, returned, prevReturned,
    sessionCharged, sessionComm, admitted, creditCount, workerJob

vars == <<available, locked, charged, poolComm, activeRoot,
          phase, sessionProfile, rev, state, returned, prevReturned,
          sessionCharged, sessionComm, admitted, creditCount, workerJob>>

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

RotateTariffRoot(r) ==
    /\ r \in TariffRoots
    /\ r # activeRoot
    /\ activeRoot' = r
    /\ UNCHANGED <<available, locked, charged, poolComm,
                   phase, sessionProfile, rev, state, returned, prevReturned,
                   sessionCharged, sessionComm, admitted, creditCount, workerJob>>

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

\* MUTANT: removes CAS predecessor (rev[s] = r /\ state[s] = job.expectedState)
\* and idempotency guard from CommitWorker!
CommitWorker(w) ==
    /\ workerJob[w].kind # "IDLE"
    /\ LET job == workerJob[w]
           s   == job.sid
           r   == job.expectedRev
       IN
       IF job.reqProfile # sessionProfile[s] \/ phase[s] # "ACTIVE" THEN
           /\ workerJob' = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<available, locked, charged, poolComm, activeRoot,
                          phase, sessionProfile, rev, state, returned, prevReturned,
                          sessionCharged, sessionComm, admitted, creditCount>>
       ELSE IF job.kind = "UPDATE" THEN
           \* BUGGY: commits without checking rev[s] = r or admitted[s][r] = NoIntent!
           /\ available'      = available + job.deltaR
           /\ locked'         = locked - job.deltaR
           /\ poolComm'       = poolComm + job.deltaR
           /\ rev'            = [rev EXCEPT ![s] = IF rev[s] <= MaxRev THEN rev[s] + 1 ELSE rev[s]]
           /\ state'          = [state EXCEPT ![s] = job.nextState]
           /\ prevReturned'   = [prevReturned EXCEPT ![s] = returned[s]]
           /\ returned'       = [returned EXCEPT ![s] = returned[s] + job.deltaR]
           /\ sessionComm'    = [sessionComm EXCEPT ![s] = sessionComm[s] + job.deltaR]
           /\ admitted'       = [admitted EXCEPT ![s][r] = IntentOf(job)]
           /\ creditCount'    = [creditCount EXCEPT ![s][r] = creditCount[s][r] + 1]
           /\ workerJob'      = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<charged, activeRoot, phase, sessionProfile, sessionCharged>>
       ELSE
           /\ available'      = available + job.deltaR
           /\ locked'         = locked - (job.deltaR + job.charge)
           /\ charged'        = charged + job.charge
           /\ poolComm'       = poolComm - sessionComm[s]
           /\ phase'          = [phase EXCEPT ![s] = "CLOSED"]
           /\ rev'            = [rev EXCEPT ![s] = IF rev[s] <= MaxRev THEN rev[s] + 1 ELSE rev[s]]
           /\ state'          = [state EXCEPT ![s] = 0]
           /\ prevReturned'   = [prevReturned EXCEPT ![s] = returned[s]]
           /\ returned'       = [returned EXCEPT ![s] = returned[s] + job.deltaR]
           /\ sessionCharged' = [sessionCharged EXCEPT ![s] = job.charge]
           /\ sessionComm'    = [sessionComm EXCEPT ![s] = 0]
           /\ admitted'       = [admitted EXCEPT ![s][r] = IntentOf(job)]
           /\ creditCount'    = [creditCount EXCEPT ![s][r] = creditCount[s][r] + 1]
           /\ workerJob'      = [workerJob EXCEPT ![w] = IdleJob]
           /\ UNCHANGED <<activeRoot, sessionProfile>>

IdempotentRetry(s, r) ==
    /\ r \in RevDomain
    /\ admitted[s][r].kind # "NONE"
    /\ UNCHANGED vars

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

Next ==
    \/ \E r \in TariffRoots : RotateTariffRoot(r)
    \/ \E s \in Sessions : Enroll(s) \/ TimeoutSession(s)
    \/ \E s \in Sessions, r \in RevDomain : IdempotentRetry(s, r)
    \/ \E w \in Workers : CommitWorker(w)
    \/ \E w \in Workers, s \in Sessions, d \in DeltaDomain : BeginVerifyUpdate(w, s, d)
    \/ \E w \in Workers, s \in Sessions, r \in TariffRoots : BeginVerifyCrossRootReplay(w, s, r)
    \/ \E w \in Workers, s \in Sessions : BeginVerifyClose(w, s)

Spec == Init /\ [][Next]_vars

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

ZeroOverdraft ==
    /\ available >= 0
    /\ locked >= 0
    /\ charged >= 0
    /\ \A s \in Sessions :
        /\ returned[s] >= 0
        /\ sessionCharged[s] >= 0
        /\ returned[s] + sessionCharged[s] <= Deposit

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
    /\ available = InitBalance - SumOver(baseDrain, Sessions) + poolComm
    /\ \A s \in Sessions :
        /\ (phase[s] = "ACTIVE"  => sessionComm[s] = returned[s])
        /\ (phase[s] # "ACTIVE"  => sessionComm[s] = 0)

SingleCreditPerRev ==
    \A s \in Sessions :
        /\ \A r \in RevDomain : creditCount[s][r] <= 1
        /\ SumOver(creditCount[s], RevDomain) = rev[s]

IdempotentRetrySafety ==
    \A s \in Sessions :
        /\ (phase[s] = "NEW" => sessionProfile[s] = 0)
        /\ (phase[s] # "NEW" => sessionProfile[s] \in TariffRoots)
        /\ \A r \in RevDomain :
            /\ (admitted[s][r] = NoIntent) <=> (creditCount[s][r] = 0)
            /\ (admitted[s][r] # NoIntent) =>
                (/\ creditCount[s][r] = 1
                 /\ admitted[s][r].reqProfile = sessionProfile[s])

MonotoneRelease ==
    \A s \in Sessions :
        /\ returned[s] >= prevReturned[s]
        /\ (phase[s] = "ACTIVE" => returned[s] <= Deposit - TrueToll)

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
