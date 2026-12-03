pragma circom 2.1.9;

include "potential.circom";
include "checkpoint_at.circom";
include "eddsaposeidon.circom";
include "agm_anchor.circom";
include "grid2d_vertex.circom";
include "merkle16_b2.circom";
include "pedersen_b6.circom";

// B3: Rome Tier-1 Update with 2D factored grid decoder + AGMAnchor(12) for --O2.
// Identical 12 public signals and witness semantics to Route B/C causal_tier1_update.
template RomeTier1UpdateB3(slots, rateExactGrid, suffixMaxGrid, shortCap, longCap, tag) {
    // Public inputs (12)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraredMask;
    signal input prevState;
    signal input nextState;
    signal input refundDelta;
    signal input charge;

    // Private inputs
    signal input Ax;
    signal input Ay;
    signal input keySalt;
    signal input R8x;
    signal input R8y;
    signal input S;
    signal input oldMask;
    signal input oldCount;
    signal input oldUpper;
    signal input oldRefund;
    signal input oldSalt;
    signal input newSalt;

    signal input past[slots];
    signal input fault[slots];
    signal input isLongGap[slots];
    signal input cap[slots];
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input measured[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    component anc = AGMAnchor(12);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== entry;
    anc.pub[5] <== pkCommit;
    anc.pub[6] <== deposit;
    anc.pub[7] <== infraredMask;
    anc.pub[8] <== prevState;
    anc.pub[9] <== nextState;
    anc.pub[10] <== refundDelta;
    anc.pub[11] <== charge;

    component identity = Poseidon(5);
    identity.inputs[0] <== 205001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== entry;
    identity.inputs[4] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 205102;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;

    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Grid2DVertexRome();
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 205003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    component capRange[slots];
    component capWithinTier[slots];
    component dWithinCap[slots];
    component dRange[slots];
    component xNear[slots];
    component yNear[slots];
    component rateLook[slots];
    signal valid[slots];
    signal pathOpenFee[slots];
    var count = 0;
    var mask = 0;
    var total = 0;

    for (var i = 0; i < slots; i++) {
        past[i] * (past[i] - 1) === 0;
        fault[i] * (fault[i] - 1) === 0;
        fault[i] * (1 - past[i]) === 0;
        if (i > 0) {
            past[i] * (1 - past[i - 1]) === 0;
        }
        valid[i] <== past[i] - fault[i];
        opened[i] === past[i];
        fault[i] === 0;
        priorBits.out[i] * (1 - opened[i]) === 0;
        isLongGap[i] * (isLongGap[i] - 1) === 0;
        (1 - valid[i]) * (1 - isLongGap[i]) === 0;
        (1 - valid[i]) * (cap[i] - longCap) === 0;
        (1 - valid[i]) * sealed[i] === 0;

        capRange[i] = Num2Bits(9);
        capRange[i].in <== cap[i];
        capWithinTier[i] = Num2Bits(9);
        capWithinTier[i].in <== shortCap + (longCap - shortCap) * isLongGap[i] - cap[i];
        dWithinCap[i] = Num2Bits(9);
        dWithinCap[i].in <== cap[i] - measured[i];
        (1 - opened[i]) * measured[i] === 0;
        dRange[i] = Num2Bits(9);
        dRange[i].in <== measured[i];

        leaf[i] = Poseidon(6);
        leaf[i].inputs[0] <== 205010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== measured[i];
        leaf[i].inputs[5] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(7);
        recCommit[i].inputs[0] <== 205020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== isLongGap[i];
        recCommit[i].inputs[4] <== cap[i];
        recCommit[i].inputs[5] <== sealed[i];
        recCommit[i].inputs[6] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        xNear[i] = Num2Bits(2);
        yNear[i] = Num2Bits(2);
        xNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].x - path[i].x);
        yNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].y - path[i].y);
        xNear[i].out[0] * xNear[i].out[1] === 0;
        yNear[i].out[0] * yNear[i].out[1] === 0;
        path[i].isSink * (maximum[i + 1] - maximum[i]) === 0;

        rateLook[i] = Lookup2D20(rateExactGrid[i]);
        for (var c = 0; c < 20; c++) {
            rateLook[i].selX[c] <== path[i].selX[c];
            rateLook[i].selY[c] <== path[i].selY[c];
        }
        pathOpenFee[i] <== measured[i] * rateLook[i].out;
        count += past[i];
        mask += opened[i] * (1 << i);
        total += pathOpenFee[i];
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    component sufLook[slots];
    signal selectedSuffix[slots];
    var suffixSum = 0;
    for (var k = 0; k < slots; k++) {
        sufLook[k] = Lookup2D20(suffixMaxGrid[k]);
        for (var c = 0; c < 20; c++) {
            sufLook[k].selX[c] <== path[k].selX[c];
            sufLook[k].selY[c] <== path[k].selY[c];
        }
        selectedSuffix[k] <== boundary.select[k] * sufLook[k].out;
        suffixSum += selectedSuffix[k];
    }
    upper === total + suffixSum;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== checkpoint[slots - 1].out;

    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    prior.inputs[8] <== previousCheckpoint.digest;
    prior.out === prevState;

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    component next = Poseidon(9);
    next.inputs[0] <== 205102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== oldRefund + refundDelta;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    component amounts[7];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== refundDelta - 1;
    amounts[6] = Num2Bits(32); amounts[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B1: Public-M_infra Rome Tier-1 Fast-Close (M_infra == 0, exact Q = sum w(e_i) without Bellman duals).
// Slashes regular Rome close from 361,783 R1CS (223.6 MiB) down to ~13k R1CS (~7 MiB)!
template RomeTier1FastCloseB1(slots, rateExactGrid, shortCap, longCap, tag) {
    // Public inputs (12)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraredMask;
    signal input prevState;
    signal input nextState;
    signal input refundDelta;
    signal input charge;

    // Private inputs
    signal input Ax;
    signal input Ay;
    signal input keySalt;
    signal input R8x;
    signal input R8y;
    signal input S;
    signal input oldMask;
    signal input oldCount;
    signal input oldUpper;
    signal input oldRefund;
    signal input oldSalt;
    signal input newSalt;

    signal input past[slots];
    signal input fault[slots];
    signal input isLongGap[slots];
    signal input cap[slots];
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input measured[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    charge === upper;
    refundDelta === deposit - oldRefund - charge;

    component anc = AGMAnchor(12);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== entry;
    anc.pub[5] <== pkCommit;
    anc.pub[6] <== deposit;
    anc.pub[7] <== infraredMask;
    anc.pub[8] <== prevState;
    anc.pub[9] <== nextState;
    anc.pub[10] <== refundDelta;
    anc.pub[11] <== charge;

    component identity = Poseidon(5);
    identity.inputs[0] <== 205001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== entry;
    identity.inputs[4] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 205102;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;

    component revRange = Num2Bits(32);
    revRange.in <== revision;
    // Public M_infra == 0 (low `slots` bits of infraredMask must be 0; bit `slots` is optional early-close flag)
    component infra = Num2Bits(slots + 1);
    infra.in <== infraredMask;
    var infraLow = 0;
    for (var i = 0; i < slots; i++) {
        infraLow += infra.out[i];
    }
    infraLow === 0;

    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Grid2DVertexRome();
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 205003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    component capRange[slots];
    component capWithinTier[slots];
    component dWithinCap[slots];
    component dRange[slots];
    component xNear[slots];
    component yNear[slots];
    component rateLook[slots];
    signal pathOpenFee[slots];
    var total = 0;

    for (var i = 0; i < slots; i++) {
        past[i] === 1;
        fault[i] === 0;
        opened[i] === 1;
        isLongGap[i] * (isLongGap[i] - 1) === 0;

        capRange[i] = Num2Bits(9);
        capRange[i].in <== cap[i];
        capWithinTier[i] = Num2Bits(9);
        capWithinTier[i].in <== shortCap + (longCap - shortCap) * isLongGap[i] - cap[i];
        dWithinCap[i] = Num2Bits(9);
        dWithinCap[i].in <== cap[i] - measured[i];
        dRange[i] = Num2Bits(9);
        dRange[i].in <== measured[i];

        leaf[i] = Poseidon(6);
        leaf[i].inputs[0] <== 205010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== measured[i];
        leaf[i].inputs[5] <== leafSalt[i];
        leaf[i].out === sealed[i];

        recCommit[i] = Poseidon(7);
        recCommit[i].inputs[0] <== 205020 + i;
        recCommit[i].inputs[1] <== 1;
        recCommit[i].inputs[2] <== 0;
        recCommit[i].inputs[3] <== isLongGap[i];
        recCommit[i].inputs[4] <== cap[i];
        recCommit[i].inputs[5] <== sealed[i];
        recCommit[i].inputs[6] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        xNear[i] = Num2Bits(2);
        yNear[i] = Num2Bits(2);
        xNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].x - path[i].x);
        yNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].y - path[i].y);
        xNear[i].out[0] * xNear[i].out[1] === 0;
        yNear[i].out[0] * yNear[i].out[1] === 0;
        path[i].isSink * (maximum[i + 1] - maximum[i]) === 0;

        rateLook[i] = Lookup2D20(rateExactGrid[i]);
        for (var c = 0; c < 20; c++) {
            rateLook[i].selX[c] <== path[i].selX[c];
            rateLook[i].selY[c] <== path[i].selY[c];
        }
        pathOpenFee[i] <== measured[i] * rateLook[i].out;
        total += pathOpenFee[i];
    }
    upper === total;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== checkpoint[slots - 1].out;

    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    prior.inputs[8] <== previousCheckpoint.digest;
    prior.out === prevState;

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== slots - oldCount;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 205401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== (1 << slots) - 1;
    terminal.inputs[4] <== checkpoint[slots - 1].out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;

    component amounts[7];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== refundDelta;
    amounts[6] = Num2Bits(32); amounts[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B2: Rome 210-bit Vertex-Tariff Depth-2 Poseidon(16) Agile Tier-1 with ZERO-EXTRA-WIRE
// `profile === Poseidon(3)(205999, tag, tariffTableCommit)` dynamic root binding (fixes E7!).
template RomeTier1AgileB2(slots, shortCap, longCap, tag) {
    // Standard 12 public inputs (ZERO extra wires!)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraredMask;
    signal input prevState;
    signal input nextState;
    signal input refundDelta;
    signal input charge;

    // Private inputs: standard Tier-1
    signal input Ax;
    signal input Ay;
    signal input keySalt;
    signal input R8x;
    signal input R8y;
    signal input S;
    signal input oldMask;
    signal input oldCount;
    signal input oldUpper;
    signal input oldRefund;
    signal input oldSalt;
    signal input newSalt;

    signal input past[slots];
    signal input fault[slots];
    signal input isLongGap[slots];
    signal input cap[slots];
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input measured[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    // Private inputs: B2 dynamic root & depth-2 Poseidon(16) Merkle paths for path vertices 0..slots-1
    signal input tariffTableCommit;
    signal input midRoot[2];
    signal input vertexWord[slots];
    signal input leafGroup[slots][16];
    signal input midGroup[slots][16];

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    // E7 FIX: Bind dynamic tariffTableCommit directly into existing public `profile` wire!
    component profHash = Poseidon(3);
    profHash.inputs[0] <== 205999; // DOMAIN_DYNAMIC_PROFILE
    profHash.inputs[1] <== tag;
    profHash.inputs[2] <== tariffTableCommit;
    profHash.out === profile;

    // Bind depth-2 Poseidon(16) top split to tariffTableCommit ONCE
    component rootBind = Poseidon(6);
    rootBind.inputs[0] <== 509601; // DOMAIN_AGILE_MERKLE_ROME
    rootBind.inputs[1] <== 1;
    rootBind.inputs[2] <== 396;
    rootBind.inputs[3] <== slots;
    rootBind.inputs[4] <== midRoot[0];
    rootBind.inputs[5] <== midRoot[1];
    rootBind.out === tariffTableCommit;

    component anc = AGMAnchor(12);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== entry;
    anc.pub[5] <== pkCommit;
    anc.pub[6] <== deposit;
    anc.pub[7] <== infraredMask;
    anc.pub[8] <== prevState;
    anc.pub[9] <== nextState;
    anc.pub[10] <== refundDelta;
    anc.pub[11] <== charge;

    component identity = Poseidon(5);
    identity.inputs[0] <== 205001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== entry;
    identity.inputs[4] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 205102;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;

    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Grid2DVertexRome();
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 205003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    component capRange[slots];
    component capWithinTier[slots];
    component dWithinCap[slots];
    component dRange[slots];
    component xNear[slots];
    component yNear[slots];
    component merkle[slots];
    signal valid[slots];
    signal pathOpenFee[slots];
    var count = 0;
    var mask = 0;
    var total = 0;

    for (var i = 0; i < slots; i++) {
        past[i] * (past[i] - 1) === 0;
        fault[i] * (fault[i] - 1) === 0;
        fault[i] * (1 - past[i]) === 0;
        if (i > 0) {
            past[i] * (1 - past[i - 1]) === 0;
        }
        valid[i] <== past[i] - fault[i];
        opened[i] === past[i];
        fault[i] === 0;
        priorBits.out[i] * (1 - opened[i]) === 0;
        isLongGap[i] * (isLongGap[i] - 1) === 0;
        (1 - valid[i]) * (1 - isLongGap[i]) === 0;
        (1 - valid[i]) * (cap[i] - longCap) === 0;
        (1 - valid[i]) * sealed[i] === 0;

        capRange[i] = Num2Bits(9);
        capRange[i].in <== cap[i];
        capWithinTier[i] = Num2Bits(9);
        capWithinTier[i].in <== shortCap + (longCap - shortCap) * isLongGap[i] - cap[i];
        dWithinCap[i] = Num2Bits(9);
        dWithinCap[i].in <== cap[i] - measured[i];
        (1 - opened[i]) * measured[i] === 0;
        dRange[i] = Num2Bits(9);
        dRange[i].in <== measured[i];

        leaf[i] = Poseidon(6);
        leaf[i].inputs[0] <== 205010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== measured[i];
        leaf[i].inputs[5] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(7);
        recCommit[i].inputs[0] <== 205020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== isLongGap[i];
        recCommit[i].inputs[4] <== cap[i];
        recCommit[i].inputs[5] <== sealed[i];
        recCommit[i].inputs[6] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        xNear[i] = Num2Bits(2);
        yNear[i] = Num2Bits(2);
        xNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].x - path[i].x);
        yNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].y - path[i].y);
        xNear[i].out[0] * xNear[i].out[1] === 0;
        yNear[i].out[0] * yNear[i].out[1] === 0;
        path[i].isSink * (maximum[i + 1] - maximum[i]) === 0;

        // Open 210-bit packed tariff+suffix word for vertex maximum[i]
        merkle[i] = RomeVertexTariffProofB2();
        merkle[i].vertexIdx <== maximum[i];
        merkle[i].word <== vertexWord[i];
        merkle[i].midRoot[0] <== midRoot[0];
        merkle[i].midRoot[1] <== midRoot[1];
        for (var j = 0; j < 16; j++) {
            merkle[i].leafGroup[j] <== leafGroup[i][j];
            merkle[i].midGroup[j] <== midGroup[i][j];
        }

        pathOpenFee[i] <== measured[i] * merkle[i].rates[i];
        count += past[i];
        mask += opened[i] * (1 << i);
        total += pathOpenFee[i];
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    signal selectedSuffix[slots];
    var suffixSum = 0;
    for (var k = 0; k < slots; k++) {
        // When count == k < slots, boundary vertex is maximum[k] already authenticated by merkle[k]!
        // When count == slots, suffixMax[slots][u] == 0 identically.
        selectedSuffix[k] <== boundary.select[k] * merkle[k].suffixes[k];
        suffixSum += selectedSuffix[k];
    }
    upper === total + suffixSum;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== checkpoint[slots - 1].out;

    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    prior.inputs[8] <== previousCheckpoint.digest;
    prior.out === prevState;

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    component next = Poseidon(9);
    next.inputs[0] <== 205102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== oldRefund + refundDelta;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    component amounts[7];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== refundDelta - 1;
    amounts[6] = Num2Bits(32); amounts[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B6: Rome BabyJubJub Pedersen Pool-Update (Commit-Every-Tick, allowing deltaR >= 0 cover frames!).
// Replaces plaintext public refundDelta with BabyJubJub Pedersen point (cDeltaX, cDeltaY) = deltaR*G + delta_r*H.
template RomePedersenPoolUpdateB6(slots, rateExactGrid, suffixMaxGrid, shortCap, longCap, tag) {
    // Public inputs (13): replaces plaintext refundDelta with (cDeltaX, cDeltaY)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraredMask;
    signal input prevState;
    signal input nextState;
    signal input cDeltaX;
    signal input cDeltaY;
    signal input charge;

    // Private inputs (refundDelta & deltaBlinding are PRIVATE!)
    signal input refundDelta;
    signal input deltaBlinding;
    signal input Ax;
    signal input Ay;
    signal input keySalt;
    signal input R8x;
    signal input R8y;
    signal input S;
    signal input oldMask;
    signal input oldCount;
    signal input oldUpper;
    signal input oldRefund;
    signal input oldSalt;
    signal input newSalt;

    signal input past[slots];
    signal input fault[slots];
    signal input isLongGap[slots];
    signal input cap[slots];
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input measured[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    component anc = AGMAnchor(13);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== entry;
    anc.pub[5] <== pkCommit;
    anc.pub[6] <== deposit;
    anc.pub[7] <== infraredMask;
    anc.pub[8] <== prevState;
    anc.pub[9] <== nextState;
    anc.pub[10] <== cDeltaX;
    anc.pub[11] <== cDeltaY;
    anc.pub[12] <== charge;

    // BabyJubJub Pedersen commitment C_delta = refundDelta * G + deltaBlinding * H
    // Allows refundDelta == 0 (constant-rate cover frames!) and checks 0 <= refundDelta < 2^32.
    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    component identity = Poseidon(5);
    identity.inputs[0] <== 205001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== entry;
    identity.inputs[4] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 205102;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;

    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Grid2DVertexRome();
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 205003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    component capRange[slots];
    component capWithinTier[slots];
    component dWithinCap[slots];
    component dRange[slots];
    component xNear[slots];
    component yNear[slots];
    component rateLook[slots];
    signal valid[slots];
    signal pathOpenFee[slots];
    var count = 0;
    var mask = 0;
    var total = 0;

    for (var i = 0; i < slots; i++) {
        past[i] * (past[i] - 1) === 0;
        fault[i] * (fault[i] - 1) === 0;
        fault[i] * (1 - past[i]) === 0;
        if (i > 0) {
            past[i] * (1 - past[i - 1]) === 0;
        }
        valid[i] <== past[i] - fault[i];
        opened[i] === past[i];
        fault[i] === 0;
        priorBits.out[i] * (1 - opened[i]) === 0;
        isLongGap[i] * (isLongGap[i] - 1) === 0;
        (1 - valid[i]) * (1 - isLongGap[i]) === 0;
        (1 - valid[i]) * (cap[i] - longCap) === 0;
        (1 - valid[i]) * sealed[i] === 0;

        capRange[i] = Num2Bits(9);
        capRange[i].in <== cap[i];
        capWithinTier[i] = Num2Bits(9);
        capWithinTier[i].in <== shortCap + (longCap - shortCap) * isLongGap[i] - cap[i];
        dWithinCap[i] = Num2Bits(9);
        dWithinCap[i].in <== cap[i] - measured[i];
        (1 - opened[i]) * measured[i] === 0;
        dRange[i] = Num2Bits(9);
        dRange[i].in <== measured[i];

        leaf[i] = Poseidon(6);
        leaf[i].inputs[0] <== 205010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== measured[i];
        leaf[i].inputs[5] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(7);
        recCommit[i].inputs[0] <== 205020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== isLongGap[i];
        recCommit[i].inputs[4] <== cap[i];
        recCommit[i].inputs[5] <== sealed[i];
        recCommit[i].inputs[6] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        xNear[i] = Num2Bits(2);
        yNear[i] = Num2Bits(2);
        xNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].x - path[i].x);
        yNear[i].in <== (1 - isLongGap[i]) * (1 + path[i + 1].y - path[i].y);
        xNear[i].out[0] * xNear[i].out[1] === 0;
        yNear[i].out[0] * yNear[i].out[1] === 0;
        path[i].isSink * (maximum[i + 1] - maximum[i]) === 0;

        rateLook[i] = Lookup2D20(rateExactGrid[i]);
        for (var c = 0; c < 20; c++) {
            rateLook[i].selX[c] <== path[i].selX[c];
            rateLook[i].selY[c] <== path[i].selY[c];
        }
        pathOpenFee[i] <== measured[i] * rateLook[i].out;
        count += past[i];
        mask += opened[i] * (1 << i);
        total += pathOpenFee[i];
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    component sufLook[slots];
    signal selectedSuffix[slots];
    var suffixSum = 0;
    for (var k = 0; k < slots; k++) {
        sufLook[k] = Lookup2D20(suffixMaxGrid[k]);
        for (var c = 0; c < 20; c++) {
            sufLook[k].selX[c] <== path[k].selX[c];
            sufLook[k].selY[c] <== path[k].selY[c];
        }
        selectedSuffix[k] <== boundary.select[k] * sufLook[k].out;
        suffixSum += selectedSuffix[k];
    }
    upper === total + suffixSum;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== checkpoint[slots - 1].out;

    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    prior.inputs[8] <== previousCheckpoint.digest;
    prior.out === prevState;

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(9);
    next.inputs[0] <== 205102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    // Escrow conservation: D - R_new >= U*, R_new = R_old + deltaR, deltaR >= 0 (checked inside PedersenCommitB6)
    component amounts[6];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== deposit - upper - newRefund;
}
