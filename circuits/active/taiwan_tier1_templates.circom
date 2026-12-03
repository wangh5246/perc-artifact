pragma circom 2.1.9;

include "potential.circom";
include "checkpoint_at.circom";
include "eddsaposeidon.circom";
include "agm_anchor.circom";
include "merkle16_b2.circom";
include "pedersen_b6.circom";

// B3: Taiwan M06A Tier-1 Update with AGMAnchor(13) for --O2.
template TaiwanTier1UpdateB3(n, bits, slots, E, edges, outOffsets, feeSmall, feeLarge, feeTrailer, profileTag, suffixMax) {
    // Public inputs (13)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input vehClass;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraMask;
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
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== profileTag;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    component anc = AGMAnchor(13);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== vehClass;
    anc.pub[5] <== entry;
    anc.pub[6] <== pkCommit;
    anc.pub[7] <== deposit;
    anc.pub[8] <== infraMask;
    anc.pub[9] <== prevState;
    anc.pub[10] <== nextState;
    anc.pub[11] <== refundDelta;
    anc.pub[12] <== charge;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    component identity = Poseidon(6);
    identity.inputs[0] <== 206001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== vehClass;
    identity.inputs[4] <== entry;
    identity.inputs[5] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 206102;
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
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Vertex(n, bits);
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 206003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    signal valid[slots];
    signal edgeSourceMatch[slots][n];
    signal observedFee[3][slots];
    var count = 0;
    var mask = 0;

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
        (1 - valid[i]) * sealed[i] === 0;

        leaf[i] = Poseidon(5);
        leaf[i].inputs[0] <== 206010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(5);
        recCommit[i].inputs[0] <== 206020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== sealed[i];
        recCommit[i].inputs[4] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        var legal = 0;
        for (var u = 0; u < n; u++) {
            var allowed = 0;
            for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
                allowed += path[i + 1].select[edges[e][1]];
            }
            edgeSourceMatch[i][u] <== path[i].select[u] * allowed;
            legal += edgeSourceMatch[i][u];
        }
        opened[i] * (1 - legal) === 0;

        var tariff[3][n] = [feeSmall, feeLarge, feeTrailer];
        for (var c = 0; c < 3; c++) {
            var fee = 0;
            for (var u = 0; u < n; u++) {
                fee += path[i].select[u] * tariff[c][u];
            }
            observedFee[c][i] <== opened[i] * fee;
        }
        count += past[i];
        mask += opened[i] * (1 << i);
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    signal selectedSuffix[3][slots + 1];
    signal classUpper[3];
    signal largeDelta;
    signal trailerDelta;
    for (var c = 0; c < 3; c++) {
        var total = 0;
        for (var k = 0; k <= slots; k++) {
            var layerFee = 0;
            for (var u = 0; u < n; u++) {
                layerFee += path[k].select[u] * suffixMax[c][k][u];
            }
            selectedSuffix[c][k] <== boundary.select[k] * layerFee;
            total += selectedSuffix[c][k];
            if (k < slots) {
                total += observedFee[c][k];
            }
        }
        classUpper[c] <== total;
    }
    largeDelta <== isLarge * (classUpper[1] - classUpper[0]);
    trailerDelta <== isTrailer * (classUpper[2] - classUpper[0]);
    upper === classUpper[0] + largeDelta + trailerDelta;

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

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    component next = Poseidon(9);
    next.inputs[0] <== 206102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== oldRefund + refundDelta;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    component amt[7];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== refundDelta - 1;
    amt[6] = Num2Bits(32); amt[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B1: Public-M_infra Taiwan M06A Tier-1 Fast-Close (M_infra == 0, exact Q = sum fee(u_i)).
template TaiwanTier1FastCloseB1(n, bits, slots, E, edges, outOffsets, feeSmall, feeLarge, feeTrailer, profileTag) {
    // Public inputs (13)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input vehClass;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraMask;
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
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== profileTag;
    charge === upper;
    refundDelta === deposit - oldRefund - charge;

    component anc = AGMAnchor(13);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== vehClass;
    anc.pub[5] <== entry;
    anc.pub[6] <== pkCommit;
    anc.pub[7] <== deposit;
    anc.pub[8] <== infraMask;
    anc.pub[9] <== prevState;
    anc.pub[10] <== nextState;
    anc.pub[11] <== refundDelta;
    anc.pub[12] <== charge;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    component identity = Poseidon(6);
    identity.inputs[0] <== 206001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== vehClass;
    identity.inputs[4] <== entry;
    identity.inputs[5] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 206102;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;

    component revRange = Num2Bits(32);
    revRange.in <== revision;
    component infra = Num2Bits(slots + 1);
    infra.in <== infraMask;
    var infraLow = 0;
    for (var i = 0; i < slots; i++) {
        infraLow += infra.out[i];
    }
    infraLow === 0;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Vertex(n, bits);
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 206003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    signal edgeSourceMatch[slots][n];
    var classSum[3] = [0, 0, 0];

    for (var i = 0; i < slots; i++) {
        past[i] === 1;
        fault[i] === 0;
        opened[i] === 1;

        leaf[i] = Poseidon(5);
        leaf[i].inputs[0] <== 206010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== leafSalt[i];
        leaf[i].out === sealed[i];

        recCommit[i] = Poseidon(5);
        recCommit[i].inputs[0] <== 206020 + i;
        recCommit[i].inputs[1] <== 1;
        recCommit[i].inputs[2] <== 0;
        recCommit[i].inputs[3] <== sealed[i];
        recCommit[i].inputs[4] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        var legal = 0;
        for (var u = 0; u < n; u++) {
            var allowed = 0;
            for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
                allowed += path[i + 1].select[edges[e][1]];
            }
            edgeSourceMatch[i][u] <== path[i].select[u] * allowed;
            legal += edgeSourceMatch[i][u];
        }
        legal === 1;

        var tariff[3][n] = [feeSmall, feeLarge, feeTrailer];
        for (var c = 0; c < 3; c++) {
            for (var u = 0; u < n; u++) {
                classSum[c] += path[i].select[u] * tariff[c][u];
            }
        }
    }
    signal largeDelta <== isLarge * (classSum[1] - classSum[0]);
    signal trailerDelta <== isTrailer * (classSum[2] - classSum[0]);
    upper === classSum[0] + largeDelta + trailerDelta;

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

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== slots - oldCount;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 206401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== (1 << slots) - 1;
    terminal.inputs[4] <== checkpoint[slots - 1].out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;

    component amt[7];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== refundDelta;
    amt[6] = Num2Bits(32); amt[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B2: Taiwan M06A Depth-2 Poseidon(16) Agile Tier-1 with ZERO-EXTRA-WIRE `profile` dynamic root binding!
template TaiwanTier1AgileB2(n, bits, slots, E, edges, outOffsets, profileTag) {
    // Standard 13 public inputs (ZERO extra wires!)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input vehClass;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraMask;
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
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    // Private inputs: dynamic root & depth-2 Poseidon(16) Merkle paths for (vehClass, maximum[i])
    signal input tariffTableCommit;
    signal input treeRoot;
    signal input vertexWord[slots];
    signal input leafGroup[slots][16];
    signal input midGroup[slots][16];

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    // E7 FIX: Zero-extra-wire dynamic tariff root binding into public `profile`!
    component profHash = Poseidon(3);
    profHash.inputs[0] <== 205999; // DOMAIN_DYNAMIC_PROFILE
    profHash.inputs[1] <== profileTag;
    profHash.inputs[2] <== tariffTableCommit;
    profHash.out === profile;

    component rootBind = Poseidon(5);
    rootBind.inputs[0] <== 509602; // DOMAIN_AGILE_MERKLE_TAIWAN
    rootBind.inputs[1] <== 2;
    rootBind.inputs[2] <== n;
    rootBind.inputs[3] <== slots;
    rootBind.inputs[4] <== treeRoot;
    rootBind.out === tariffTableCommit;

    component anc = AGMAnchor(13);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== vehClass;
    anc.pub[5] <== entry;
    anc.pub[6] <== pkCommit;
    anc.pub[7] <== deposit;
    anc.pub[8] <== infraMask;
    anc.pub[9] <== prevState;
    anc.pub[10] <== nextState;
    anc.pub[11] <== refundDelta;
    anc.pub[12] <== charge;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    component identity = Poseidon(6);
    identity.inputs[0] <== 206001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== vehClass;
    identity.inputs[4] <== entry;
    identity.inputs[5] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 206102;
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
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Vertex(n, bits);
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 206003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    component merkle[slots];
    signal valid[slots];
    signal edgeSourceMatch[slots][n];
    signal observedFee[slots];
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
        (1 - valid[i]) * sealed[i] === 0;

        leaf[i] = Poseidon(5);
        leaf[i].inputs[0] <== 206010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(5);
        recCommit[i].inputs[0] <== 206020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== sealed[i];
        recCommit[i].inputs[4] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        var legal = 0;
        for (var u = 0; u < n; u++) {
            var allowed = 0;
            for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
                allowed += path[i + 1].select[edges[e][1]];
            }
            edgeSourceMatch[i][u] <== path[i].select[u] * allowed;
            legal += edgeSourceMatch[i][u];
        }
        opened[i] * (1 - legal) === 0;

        merkle[i] = TaiwanVertexTariffProofB2();
        merkle[i].leafIdx <== vehClass * n + maximum[i];
        merkle[i].word <== vertexWord[i];
        merkle[i].treeRoot <== treeRoot;
        for (var j = 0; j < 16; j++) {
            merkle[i].leafGroup[j] <== leafGroup[i][j];
            merkle[i].midGroup[j] <== midGroup[i][j];
        }

        observedFee[i] <== opened[i] * merkle[i].rate;
        total += observedFee[i];
        count += past[i];
        mask += opened[i] * (1 << i);
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    signal selectedSuffix[slots];
    var suffixSum = 0;
    for (var k = 0; k < slots; k++) {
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

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    component next = Poseidon(9);
    next.inputs[0] <== 206102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== oldRefund + refundDelta;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    component amt[7];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== refundDelta - 1;
    amt[6] = Num2Bits(32); amt[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B6: Taiwan M06A BabyJubJub Pedersen Pool-Update (allowing deltaR >= 0 cover frames!).
template TaiwanPedersenPoolUpdateB6(n, bits, slots, E, edges, outOffsets, feeSmall, feeLarge, feeTrailer, profileTag, suffixMax) {
    // Public inputs (14)
    signal input relTag;
    signal input sid;
    signal input revision;
    signal input profile;
    signal input vehClass;
    signal input entry;
    signal input pkCommit;
    signal input deposit;
    signal input infraMask;
    signal input prevState;
    signal input nextState;
    signal input cDeltaX;
    signal input cDeltaY;
    signal input charge;

    // Private inputs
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
    signal input sealed[slots];
    signal input recSalt[slots];
    signal input opened[slots];
    signal input leafSalt[slots];
    signal input maximum[slots + 1];
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== profileTag;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    component anc = AGMAnchor(14);
    anc.pub[0] <== relTag;
    anc.pub[1] <== sid;
    anc.pub[2] <== revision;
    anc.pub[3] <== profile;
    anc.pub[4] <== vehClass;
    anc.pub[5] <== entry;
    anc.pub[6] <== pkCommit;
    anc.pub[7] <== deposit;
    anc.pub[8] <== infraMask;
    anc.pub[9] <== prevState;
    anc.pub[10] <== nextState;
    anc.pub[11] <== cDeltaX;
    anc.pub[12] <== cDeltaY;
    anc.pub[13] <== charge;

    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    component identity = Poseidon(6);
    identity.inputs[0] <== 206001;
    identity.inputs[1] <== sid;
    identity.inputs[2] <== profile;
    identity.inputs[3] <== vehClass;
    identity.inputs[4] <== entry;
    identity.inputs[5] <== pkCommit;

    component pk = Poseidon(3);
    pk.inputs[0] <== Ax;
    pk.inputs[1] <== Ay;
    pk.inputs[2] <== keySalt;
    pk.out === pkCommit;

    component prior = Poseidon(9);
    prior.inputs[0] <== 206102;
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
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component path[slots + 1];
    for (var i = 0; i <= slots; i++) {
        path[i] = Vertex(n, bits);
        path[i].index <== maximum[i];
    }
    maximum[0] === entry;

    component header = Poseidon(3);
    header.inputs[0] <== 206003;
    header.inputs[1] <== identity.out;
    header.inputs[2] <== slots;

    component recCommit[slots];
    component checkpoint[slots];
    component leaf[slots];
    signal valid[slots];
    signal edgeSourceMatch[slots][n];
    signal observedFee[3][slots];
    var count = 0;
    var mask = 0;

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
        (1 - valid[i]) * sealed[i] === 0;

        leaf[i] = Poseidon(5);
        leaf[i].inputs[0] <== 206010 + i;
        leaf[i].inputs[1] <== identity.out;
        leaf[i].inputs[2] <== maximum[i];
        leaf[i].inputs[3] <== maximum[i + 1];
        leaf[i].inputs[4] <== leafSalt[i];
        opened[i] * (leaf[i].out - sealed[i]) === 0;

        recCommit[i] = Poseidon(5);
        recCommit[i].inputs[0] <== 206020 + i;
        recCommit[i].inputs[1] <== past[i];
        recCommit[i].inputs[2] <== fault[i];
        recCommit[i].inputs[3] <== sealed[i];
        recCommit[i].inputs[4] <== recSalt[i];
        checkpoint[i] = Poseidon(2);
        checkpoint[i].inputs[0] <== (i == 0) ? header.out : checkpoint[i - 1].out;
        checkpoint[i].inputs[1] <== recCommit[i].out;

        var legal = 0;
        for (var u = 0; u < n; u++) {
            var allowed = 0;
            for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
                allowed += path[i + 1].select[edges[e][1]];
            }
            edgeSourceMatch[i][u] <== path[i].select[u] * allowed;
            legal += edgeSourceMatch[i][u];
        }
        opened[i] * (1 - legal) === 0;

        var tariff[3][n] = [feeSmall, feeLarge, feeTrailer];
        for (var c = 0; c < 3; c++) {
            var fee = 0;
            for (var u = 0; u < n; u++) {
                fee += path[i].select[u] * tariff[c][u];
            }
            observedFee[c][i] <== opened[i] * fee;
        }
        count += past[i];
        mask += opened[i] * (1 << i);
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    signal selectedSuffix[3][slots + 1];
    signal classUpper[3];
    signal largeDelta;
    signal trailerDelta;
    for (var c = 0; c < 3; c++) {
        var total = 0;
        for (var k = 0; k <= slots; k++) {
            var layerFee = 0;
            for (var u = 0; u < n; u++) {
                layerFee += path[k].select[u] * suffixMax[c][k][u];
            }
            selectedSuffix[c][k] <== boundary.select[k] * layerFee;
            total += selectedSuffix[c][k];
            if (k < slots) {
                total += observedFee[c][k];
            }
        }
        classUpper[c] <== total;
    }
    largeDelta <== isLarge * (classUpper[1] - classUpper[0]);
    trailerDelta <== isTrailer * (classUpper[2] - classUpper[0]);
    upper === classUpper[0] + largeDelta + trailerDelta;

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

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== count - oldCount;
    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }
    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(9);
    next.inputs[0] <== 206102;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newSalt;
    next.inputs[8] <== currentCheckpoint.digest;
    next.out === nextState;

    component amt[6];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== deposit - upper - newRefund;
}
