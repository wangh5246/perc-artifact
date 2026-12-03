pragma circom 2.1.9;

include "bitify.circom";
include "poseidon.circom";
include "eddsaposeidon.circom";
include "potential.circom";
include "checkpoint_at.circom";
include "agm_anchor.circom";
include "grid2d_vertex.circom";
include "tropical_b1.circom";
include "pedersen_b6.circom";
include "tier2_pool_b6.circom";

// ============================================================================
// PERC unified Unified-Domain Dual-Frontier Pool-Aggregate State Machine Templates
//
// Shared Poseidon(11) state commitment across ALL 8 Pool-Aggregate relations:
//   state = Poseidon(11)(
//       DOM,                // 205104 (Rome) | 206104 (Taiwan)
//       identity,           // Poseidon(5/6) session identity
//       revision,           // monotonic revision counter (0 at genesis)
//       mask,               // opened-slot bitmask
//       count,              // number of advanced slots (0..slots)
//       upper,              // coupled upper bound U^*
//       refund,             // hidden cumulative pool release R_k
//       blinding,           // hidden cumulative Pedersen blinder r_k mod BJ_SUBORDER
//       salt,               // state blinding salt
//       checkpoint,         // streaming prefix checkpoint (header at count=0)
//       dualFrontierCommit  // PackDualFrontier396 / PackDualFrontier65
//   )
//
// Dual-Frontier Packing:
//   - Rome   (PackDualFrontier396): 6 vertices/word (37b/vertex = 222b/word) x 66 words
//     -> 5x Poseidon(16) + Poseidon(6)(205802, h[0..4]).
//   - Taiwan (PackDualFrontier65):  8 vertices/word (31b/vertex = 248b/word) x 9 words
//     -> Poseidon(10)(206802, words[0..8]).
//
// Zero-Residual-Leak Public Close Layout (identical for fast_close_unified & dispute_close_lu_unified):
//   - Rome (13 pub):   [relTag, sid, revision, profile, entry, pkCommit, deposit,
//                       infraredMask, prevState, nextState, refundDelta(===0),
//                       lowerBound, disputeGap]
//   - Taiwan (14 pub): [relTag, sid, revision, profile, vehClass, entry, pkCommit, deposit,
//                       infraMask, prevState, nextState, refundDelta(===0),
//                       lowerBound, disputeGap]
// ============================================================================

template PackDualFrontier396(checkRange) {
    signal input fMin[396];
    signal input fMax[396];
    signal input live[396];
    signal output commit;

    component fMinBits[396];
    component fMaxBits[396];
    if (checkRange == 1) {
        for (var u = 0; u < 396; u++) {
            live[u] * (live[u] - 1) === 0;
            fMinBits[u] = Num2Bits(18);
            fMinBits[u].in <== fMin[u];
            fMaxBits[u] = Num2Bits(18);
            fMaxBits[u].in <== fMax[u];
        }
    }

    // 6 vertices/word x 37 bits/vertex = 222 bits/word (< 253 bits), 66 words total
    signal words[66];
    for (var w = 0; w < 66; w++) {
        var acc = 0;
        var shift = 1;
        for (var j = 0; j < 6; j++) {
            var u = w * 6 + j;
            acc += (live[u] + fMin[u] * 2 + fMax[u] * 524288) * shift;
            shift *= 137438953472; // 2^37
        }
        words[w] <== acc;
    }

    component h[5];
    for (var b = 0; b < 5; b++) {
        h[b] = Poseidon(16);
        for (var j = 0; j < 16; j++) {
            var idx = b * 16 + j;
            h[b].inputs[j] <== (idx < 66) ? words[idx] : 0;
        }
    }

    component top = Poseidon(6);
    top.inputs[0] <== 205802; // DOMAIN_ROME_DUAL_FRONTIER_PACK
    for (var b = 0; b < 5; b++) {
        top.inputs[1 + b] <== h[b].out;
    }
    commit <== top.out;
}

template PackDualFrontier65(checkRange) {
    signal input fMin[65];
    signal input fMax[65];
    signal input live[65];
    signal output commit;

    component fMinBits[65];
    component fMaxBits[65];
    if (checkRange == 1) {
        for (var u = 0; u < 65; u++) {
            live[u] * (live[u] - 1) === 0;
            fMinBits[u] = Num2Bits(15);
            fMinBits[u].in <== fMin[u];
            fMaxBits[u] = Num2Bits(15);
            fMaxBits[u].in <== fMax[u];
        }
    }

    // 8 vertices/word x 31 bits/vertex = 248 bits/word (< 253 bits), 9 words total
    signal words[9];
    for (var w = 0; w < 9; w++) {
        var acc = 0;
        var shift = 1;
        for (var j = 0; j < 8; j++) {
            var u = w * 8 + j;
            if (u < 65) {
                acc += (live[u] + fMin[u] * 2 + fMax[u] * 65536) * shift;
            }
            shift *= 2147483648; // 2^31
        }
        words[w] <== acc;
    }

    component top = Poseidon(10);
    top.inputs[0] <== 206802; // DOMAIN_TAIWAN_DUAL_FRONTIER_PACK
    for (var w = 0; w < 9; w++) {
        top.inputs[1 + w] <== words[w];
    }
    commit <== top.out;
}

// ============================================================================
// 1. RomePoolTier1UpdateV6 (13 public wires)
// ============================================================================
template RomePoolTier1UpdateV6(slots, cellX, cellY, rateExactGrid, suffixMaxGrid, shortCap, longCap, tag) {
    // Public inputs (13)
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

    // Private inputs
    signal input refundDelta;
    signal input deltaBlinding;
    signal input oldBlinding;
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

    // B6 BabyJubJub Pedersen commitment C_delta = refundDelta * G + deltaBlinding * H (deltaR >= 0)
    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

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
    signal accrued[slots + 1];
    accrued[0] <== 0;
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
        accrued[i + 1] <== accrued[i] + pathOpenFee[i];
        count += past[i];
        mask += opened[i] * (1 << i);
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
    upper === accrued[slots] + suffixSum;

    // Streaming prefix checkpoints (identical chain to Tier-2!)
    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }

    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }

    // Hardware OBU EdDSA-Poseidon signature over current streaming prefix checkpoint
    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== currentCheckpoint.digest;

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== count - oldCount;

    // Singleton dual frontier at oldCount: (fMin[u_old]=C_old, fMax[u_old]=C_old, live[u_old]=1)
    component oldBoundary = Vertex(slots + 1, 4);
    oldBoundary.index <== oldCount;
    signal oldAccTerm[slots + 1];
    var oldAccSum = 0;
    for (var k = 0; k <= slots; k++) {
        oldAccTerm[k] <== oldBoundary.select[k] * accrued[k];
        oldAccSum += oldAccTerm[k];
    }
    signal oldAccrued <== oldAccSum;

    signal oldSelXTerm[slots + 1][20];
    signal oldSelYTerm[slots + 1][20];
    signal oldSelX[20];
    signal oldSelY[20];
    for (var c = 0; c < 20; c++) {
        var sx = 0;
        var sy = 0;
        for (var k = 0; k <= slots; k++) {
            oldSelXTerm[k][c] <== oldBoundary.select[k] * path[k].selX[c];
            oldSelYTerm[k][c] <== oldBoundary.select[k] * path[k].selY[c];
            sx += oldSelXTerm[k][c];
            sy += oldSelYTerm[k][c];
        }
        oldSelX[c] <== sx;
        oldSelY[c] <== sy;
    }
    signal oldLive[396];
    signal oldF[396];
    for (var u = 0; u < 396; u++) {
        oldLive[u] <== oldSelY[cellY[u]] * oldSelX[cellX[u]];
        oldF[u] <== oldLive[u] * oldAccrued;
    }
    component oldPack = PackDualFrontier396(0);
    for (var u = 0; u < 396; u++) {
        oldPack.fMin[u] <== oldF[u];
        oldPack.fMax[u] <== oldF[u];
        oldPack.live[u] <== oldLive[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 205104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== previousCheckpoint.digest;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    // Singleton dual frontier at count: (fMin[u_k]=C_k, fMax[u_k]=C_k, live[u_k]=1)
    signal newSelXTerm[slots + 1][20];
    signal newSelYTerm[slots + 1][20];
    signal newSelX[20];
    signal newSelY[20];
    for (var c = 0; c < 20; c++) {
        var sx = 0;
        var sy = 0;
        for (var k = 0; k <= slots; k++) {
            newSelXTerm[k][c] <== boundary.select[k] * path[k].selX[c];
            newSelYTerm[k][c] <== boundary.select[k] * path[k].selY[c];
            sx += newSelXTerm[k][c];
            sy += newSelYTerm[k][c];
        }
        newSelX[c] <== sx;
        newSelY[c] <== sy;
    }
    signal newLive[396];
    signal newF[396];
    for (var v = 0; v < 396; v++) {
        newLive[v] <== newSelY[cellY[v]] * newSelX[cellX[v]];
        newF[v] <== newLive[v] * accrued[slots];
    }
    component newPack = PackDualFrontier396(0);
    for (var v = 0; v < 396; v++) {
        newPack.fMin[v] <== newF[v];
        newPack.fMax[v] <== newF[v];
        newPack.live[v] <== newLive[v];
    }

    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(11);
    next.inputs[0] <== 205104;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newBlinding;
    next.inputs[8] <== newSalt;
    next.inputs[9] <== currentCheckpoint.digest;
    next.inputs[10] <== newPack.commit;
    next.out === nextState;

    // Escrow conservation: D - U^* - R_new >= 0, oldUpper >= upper
    component amounts[6];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== deposit - upper - newRefund;
}

// ============================================================================
// 2. TaiwanPoolTier1UpdateV6 (14 public wires)
// ============================================================================
template TaiwanPoolTier1UpdateV6(n, bits, slots, E, edges, outOffsets, feeSmall, feeLarge, feeTrailer, profileTag, suffixMax) {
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
    signal input oldBlinding;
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

    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    signal effFee[n];
    for (var u = 0; u < n; u++) {
        effFee[u] <== feeSmall[u]
            + isLarge * (feeLarge[u] - feeSmall[u])
            + isTrailer * (feeTrailer[u] - feeSmall[u]);
    }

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
    component selFee[slots];
    signal valid[slots];
    signal edgeSourceMatch[slots][n];
    signal pathOpenFee[slots];
    signal accrued[slots + 1];
    accrued[0] <== 0;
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

        selFee[i] = SelectSignal(n);
        for (var u = 0; u < n; u++) {
            selFee[i].select[u] <== path[i].select[u];
            selFee[i].values[u] <== effFee[u];
        }
        pathOpenFee[i] <== opened[i] * selFee[i].out;
        accrued[i + 1] <== accrued[i] + pathOpenFee[i];
        count += past[i];
        mask += opened[i] * (1 << i);
    }

    component boundary = Vertex(slots + 1, 4);
    boundary.index <== count;
    signal selectedSuffix[3][slots + 1];
    signal classSuf[3];
    for (var c = 0; c < 3; c++) {
        var sTot = 0;
        for (var k = 0; k <= slots; k++) {
            var layerFee = 0;
            for (var u = 0; u < n; u++) {
                layerFee += path[k].select[u] * suffixMax[c][k][u];
            }
            selectedSuffix[c][k] <== boundary.select[k] * layerFee;
            sTot += selectedSuffix[c][k];
        }
        classSuf[c] <== sTot;
    }
    signal sufLargeDelta <== isLarge * (classSuf[1] - classSuf[0]);
    signal sufTrailerDelta <== isTrailer * (classSuf[2] - classSuf[0]);
    upper === accrued[slots] + classSuf[0] + sufLargeDelta + sufTrailerDelta;

    component previousCheckpoint = CheckpointAt(slots);
    previousCheckpoint.count <== oldCount;
    previousCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        previousCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }

    component currentCheckpoint = CheckpointAt(slots);
    currentCheckpoint.count <== count;
    currentCheckpoint.chain[0] <== header.out;
    for (var j = 0; j < slots; j++) {
        currentCheckpoint.chain[j + 1] <== checkpoint[j].out;
    }

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== currentCheckpoint.digest;

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== count - oldCount;

    // Singleton dual frontier at oldCount
    component oldBoundary = Vertex(slots + 1, 4);
    oldBoundary.index <== oldCount;
    signal oldAccTerm[slots + 1];
    var oldAccSum = 0;
    for (var k = 0; k <= slots; k++) {
        oldAccTerm[k] <== oldBoundary.select[k] * accrued[k];
        oldAccSum += oldAccTerm[k];
    }
    signal oldAccrued <== oldAccSum;

    signal oldLiveTerm[slots + 1][n];
    signal oldLive[n];
    signal oldF[n];
    for (var u = 0; u < n; u++) {
        var lv = 0;
        for (var k = 0; k <= slots; k++) {
            oldLiveTerm[k][u] <== oldBoundary.select[k] * path[k].select[u];
            lv += oldLiveTerm[k][u];
        }
        oldLive[u] <== lv;
        oldF[u] <== oldLive[u] * oldAccrued;
    }
    component oldPack = PackDualFrontier65(0);
    for (var u = 0; u < n; u++) {
        oldPack.fMin[u] <== oldF[u];
        oldPack.fMax[u] <== oldF[u];
        oldPack.live[u] <== oldLive[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 206104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== previousCheckpoint.digest;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    // Singleton dual frontier at count
    signal newLiveTerm[slots + 1][n];
    signal newLive[n];
    signal newF[n];
    for (var v = 0; v < n; v++) {
        var lv = 0;
        for (var k = 0; k <= slots; k++) {
            newLiveTerm[k][v] <== boundary.select[k] * path[k].select[v];
            lv += newLiveTerm[k][v];
        }
        newLive[v] <== lv;
        newF[v] <== newLive[v] * accrued[slots];
    }
    component newPack = PackDualFrontier65(0);
    for (var v = 0; v < n; v++) {
        newPack.fMin[v] <== newF[v];
        newPack.fMax[v] <== newF[v];
        newPack.live[v] <== newLive[v];
    }

    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(11);
    next.inputs[0] <== 206104;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== mask;
    next.inputs[4] <== count;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newBlinding;
    next.inputs[8] <== newSalt;
    next.inputs[9] <== currentCheckpoint.digest;
    next.inputs[10] <== newPack.commit;
    next.out === nextState;

    component amt[6];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== deposit - upper - newRefund;
}

// ============================================================================
// 3. RomePoolTier2UpdateV6 (13 public wires)
//    1-layer forward dual (min-tropical OFFSET-val + max-tropical OFFSET+val)
//    frontier propagation from Poseidon(11) prevState -> Poseidon(11) nextState.
// ============================================================================
template RomePoolTier2UpdateV6(slots, cellX, cellY, sink, rateExact, rateUpper, rateExactGrid,
                               shortCap, longCap, tag, suffixMax) {
    // Public inputs (13)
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

    // Private inputs
    signal input refundDelta;
    signal input deltaBlinding;
    signal input oldBlinding;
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
    signal input oldCheckpoint;
    signal input newSalt;

    signal input fMinOld[396];
    signal input fMaxOld[396];
    signal input liveOld[396];

    signal input fault;
    signal input isLongGap;
    signal input cap;
    signal input sealed;
    signal input recSalt;
    signal input opened;
    signal input measured;
    signal input leafSalt;
    signal input curU;
    signal input curV;

    signal input argMaxV;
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

    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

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

    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component stepSel = Vertex(slots, 3);
    stepSel.index <== oldCount;

    component infraPick = SelectSignal(slots);
    component priorBitPick = SelectSignal(slots);
    var slotBitPos = 0;
    for (var i = 0; i < slots; i++) {
        infraPick.select[i] <== stepSel.select[i];
        infraPick.values[i] <== infra.out[i];
        priorBitPick.select[i] <== stepSel.select[i];
        priorBitPick.values[i] <== priorBits.out[i];
        slotBitPos += stepSel.select[i] * (1 << i);
    }
    priorBitPick.out === 0;
    signal newMask <== oldMask + opened * slotBitPos;

    fault * (fault - 1) === 0;
    signal valid <== 1 - fault;
    opened * (opened - 1) === 0;
    opened * (1 - valid) === 0;
    isLongGap * (isLongGap - 1) === 0;
    (1 - valid) * (1 - isLongGap) === 0;
    (1 - valid) * (cap - longCap) === 0;
    (1 - valid) * sealed === 0;
    signal excuse <== fault * infraPick.out;
    signal paidCap <== (1 - excuse) * cap;

    component capRange = Num2Bits(9);
    capRange.in <== cap;
    component capWithinTier = Num2Bits(9);
    capWithinTier.in <== shortCap + (longCap - shortCap) * isLongGap - cap;
    component dWithinCap = Num2Bits(9);
    dWithinCap.in <== cap - measured;
    (1 - opened) * measured === 0;
    component dRange = Num2Bits(9);
    dRange.in <== measured;

    component gU = Grid2DVertexRome(); gU.index <== curU;
    component gV = Grid2DVertexRome(); gV.index <== curV;

    signal openShort <== opened * (1 - isLongGap);
    component xNear = Num2Bits(2);
    component yNear = Num2Bits(2);
    xNear.in <== openShort * (1 + gV.x - gU.x);
    yNear.in <== openShort * (1 + gV.y - gU.y);
    xNear.out[0] * xNear.out[1] === 0;
    yNear.out[0] * yNear.out[1] === 0;
    signal openSink <== opened * gU.isSink;
    openSink * (curV - curU) === 0;

    component leaf = Poseidon(6);
    leaf.inputs[0] <== 205010 + oldCount;
    leaf.inputs[1] <== identity.out;
    leaf.inputs[2] <== curU;
    leaf.inputs[3] <== curV;
    leaf.inputs[4] <== measured;
    leaf.inputs[5] <== leafSalt;
    opened * (leaf.out - sealed) === 0;

    component recCommit = Poseidon(7);
    recCommit.inputs[0] <== 205020 + oldCount;
    recCommit.inputs[1] <== 1;
    recCommit.inputs[2] <== fault;
    recCommit.inputs[3] <== isLongGap;
    recCommit.inputs[4] <== cap;
    recCommit.inputs[5] <== sealed;
    recCommit.inputs[6] <== recSalt;

    component newChk = Poseidon(2);
    newChk.inputs[0] <== oldCheckpoint;
    newChk.inputs[1] <== recCommit.out;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== newChk.out;

    component oldPack = PackDualFrontier396(1);
    for (var u = 0; u < 396; u++) {
        oldPack.fMin[u] <== fMinOld[u];
        oldPack.fMax[u] <== fMaxOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 205104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== oldCheckpoint;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    // ---- 1-Layer Dual Forward-Frontier Tropical Convolution ----
    var OFFSET = 524288; // 2^19

    signal encMinOld[396];
    signal encMaxOld[396];
    for (var u = 0; u < 396; u++) {
        encMinOld[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        encMaxOld[u] <== liveOld[u] * (OFFSET + fMaxOld[u]);
    }
    component selOldMinU = SelectGrid2D396(cellX, cellY);
    component selOldMaxU = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        selOldMinU.selX[c] <== gU.selX[c]; selOldMinU.selY[c] <== gU.selY[c];
        selOldMaxU.selX[c] <== gU.selX[c]; selOldMaxU.selY[c] <== gU.selY[c];
    }
    for (var u = 0; u < 396; u++) {
        selOldMinU.values[u] <== encMinOld[u];
        selOldMaxU.values[u] <== encMaxOld[u];
    }
    component openLiveCheck = BoundedSlack(18);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldMaxU.out;
    openLiveCheck.right <== OFFSET;

    component rateLook[slots];
    component ratePick = SelectSignal(slots);
    for (var i = 0; i < slots; i++) {
        rateLook[i] = Lookup2D20(rateExactGrid[i]);
        for (var c = 0; c < 20; c++) {
            rateLook[i].selX[c] <== gU.selX[c];
            rateLook[i].selY[c] <== gU.selY[c];
        }
        ratePick.select[i] <== stepSel.select[i];
        ratePick.values[i] <== rateLook[i].out;
    }
    signal openFee <== measured * ratePick.out;
    signal openMinVal <== selOldMinU.out - openFee;
    signal openMaxVal <== selOldMaxU.out + openFee;

    signal isCurV[396];
    signal openMinEnc[396];
    signal openMaxEnc[396];
    for (var v = 0; v < 396; v++) {
        isCurV[v] <== gV.selY[cellY[v]] * gV.selX[cellX[v]];
        openMinEnc[v] <== isCurV[v] * openMinVal;
        openMaxEnc[v] <== isCurV[v] * openMaxVal;
    }

    // Unopened branch: min uses d_min = 0 (step fee 0), max uses paidCap * rateUpper
    signal stepFeeMax[396];
    signal srcMinEnc[396];
    signal srcMaxEnc[396];
    for (var u = 0; u < 396; u++) {
        var rUpper = 0;
        for (var i = 0; i < slots; i++) {
            rUpper += stepSel.select[i] * rateUpper[i][u];
        }
        stepFeeMax[u] <== paidCap * rUpper;
        srcMinEnc[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        srcMaxEnc[u] <== liveOld[u] * (OFFSET + fMaxOld[u] + stepFeeMax[u]);
    }

    var gridCell[20][20];
    for (var r = 0; r < 20; r++) {
        for (var c = 0; c < 20; c++) { gridCell[r][c] = -1; }
    }
    for (var u = 0; u < 396; u++) {
        if (sink[u] == 0) { gridCell[cellY[u]][cellX[u]] = u; }
    }

    component rowMin[20]; component rowMax[20];
    for (var r = 0; r < 20; r++) {
        rowMin[r] = SlidingMax3Len20(20);
        rowMax[r] = SlidingMax3Len20(20);
        for (var c = 0; c < 20; c++) {
            if (gridCell[r][c] >= 0) {
                rowMin[r].in[c] <== srcMinEnc[gridCell[r][c]];
                rowMax[r].in[c] <== srcMaxEnc[gridCell[r][c]];
            } else {
                rowMin[r].in[c] <== 0;
                rowMax[r].in[c] <== 0;
            }
        }
    }
    component colMin[20]; component colMax[20];
    for (var c = 0; c < 20; c++) {
        colMin[c] = SlidingMax3Len20(20);
        colMax[c] = SlidingMax3Len20(20);
        for (var r = 0; r < 20; r++) {
            colMin[c].in[r] <== rowMin[r].out[c];
            colMax[c].in[r] <== rowMax[r].out[c];
        }
    }
    var coverCenters[7] = [1, 4, 7, 10, 13, 16, 18];
    component cliqueMin = MaxArray(49, 20);
    component cliqueMax = MaxArray(49, 20);
    for (var ir = 0; ir < 7; ir++) {
        for (var ic = 0; ic < 7; ic++) {
            cliqueMin.in[ir * 7 + ic] <== colMin[coverCenters[ic]].out[coverCenters[ir]];
            cliqueMax.in[ir * 7 + ic] <== colMax[coverCenters[ic]].out[coverCenters[ir]];
        }
    }

    signal nonSinkMin[396]; signal unopenMinEnc[396];
    signal nonSinkMax[396]; signal unopenMaxEnc[396];
    component sinkMinM[2]; component sinkMaxM[2];
    var sIdx = 0;
    for (var v = 0; v < 396; v++) {
        var bm = colMin[cellX[v]].out[cellY[v]];
        var bx = colMax[cellX[v]].out[cellY[v]];
        nonSinkMin[v] <== bm + isLongGap * (cliqueMin.out - bm);
        nonSinkMax[v] <== bx + isLongGap * (cliqueMax.out - bx);
        if (sink[v] == 1) {
            sinkMinM[sIdx] = Max2(20); sinkMinM[sIdx].a <== nonSinkMin[v]; sinkMinM[sIdx].b <== srcMinEnc[v];
            unopenMinEnc[v] <== sinkMinM[sIdx].out;
            sinkMaxM[sIdx] = Max2(20); sinkMaxM[sIdx].a <== nonSinkMax[v]; sinkMaxM[sIdx].b <== srcMaxEnc[v];
            unopenMaxEnc[v] <== sinkMaxM[sIdx].out;
            sIdx += 1;
        } else {
            unopenMinEnc[v] <== nonSinkMin[v];
            unopenMaxEnc[v] <== nonSinkMax[v];
        }
    }

    signal encMinNew[396]; signal encMaxNew[396];
    signal liveNew[396];
    signal fMinNew[396]; signal fMaxNew[396];
    signal termBound[396];
    component termSlack[396];
    component minLeMax[396];
    for (var v = 0; v < 396; v++) {
        encMinNew[v] <== unopenMinEnc[v] + opened * (openMinEnc[v] - unopenMinEnc[v]);
        encMaxNew[v] <== unopenMaxEnc[v] + opened * (openMaxEnc[v] - unopenMaxEnc[v]);
        liveNew[v] <-- (encMaxNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fMinNew[v] <== liveNew[v] * OFFSET - encMinNew[v];
        fMaxNew[v] <== encMaxNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fMinNew[v] === 0;
        (1 - liveNew[v]) * fMaxNew[v] === 0;

        var nxtSuf = 0;
        for (var i = 0; i < slots; i++) {
            nxtSuf += stepSel.select[i] * suffixMax[i + 1][v];
        }
        termBound[v] <== fMaxNew[v] + nxtSuf;

        // Dual upper bound & injective range guarantee 0 <= fMinNew[v] <= fMaxNew[v] <= upper < 2^18
        termSlack[v] = BoundedSlack(18);
        termSlack[v].enable <== liveNew[v];
        termSlack[v].left <== upper;
        termSlack[v].right <== termBound[v];

        minLeMax[v] = BoundedSlack(18);
        minLeMax[v].enable <== liveNew[v];
        minLeMax[v].left <== fMaxNew[v];
        minLeMax[v].right <== fMinNew[v];
    }

    component gArg = Grid2DVertexRome(); gArg.index <== argMaxV;
    component selArgLive = SelectGrid2D396(cellX, cellY);
    component selArgTerm = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        selArgLive.selX[c] <== gArg.selX[c]; selArgLive.selY[c] <== gArg.selY[c];
        selArgTerm.selX[c] <== gArg.selX[c]; selArgTerm.selY[c] <== gArg.selY[c];
    }
    for (var v = 0; v < 396; v++) {
        selArgLive.values[v] <== liveNew[v];
        selArgTerm.values[v] <== termBound[v];
    }
    selArgLive.out === 1;
    selArgTerm.out === upper;

    component newPack = PackDualFrontier396(0);
    for (var v = 0; v < 396; v++) {
        newPack.fMin[v] <== fMinNew[v];
        newPack.fMax[v] <== fMaxNew[v];
        newPack.live[v] <== liveNew[v];
    }
    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(11);
    next.inputs[0] <== 205104;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== newMask;
    next.inputs[4] <== oldCount + 1;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newBlinding;
    next.inputs[8] <== newSalt;
    next.inputs[9] <== newChk.out;
    next.inputs[10] <== newPack.commit;
    next.out === nextState;

    component amounts[6];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== deposit - upper - newRefund;
}

// ============================================================================
// 4. TaiwanPoolTier2UpdateV6 (14 public wires)
// ============================================================================
template TaiwanPoolTier2UpdateV6(n, bits, slots, E, edges, outOffsets, inEdges, inOffsets, nInMaxOps,
                                 feeSmall, feeLarge, feeTrailer, profileTag, suffixMax) {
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
    signal input oldBlinding;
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
    signal input oldCheckpoint;
    signal input newSalt;

    signal input fMinOld[n];
    signal input fMaxOld[n];
    signal input liveOld[n];

    signal input fault;
    signal input sealed;
    signal input recSalt;
    signal input opened;
    signal input leafSalt;
    signal input curU;
    signal input curV;

    signal input argMaxV;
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

    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    signal effFee[n];
    for (var u = 0; u < n; u++) {
        effFee[u] <== feeSmall[u]
            + isLarge * (feeLarge[u] - feeSmall[u])
            + isTrailer * (feeTrailer[u] - feeSmall[u]);
    }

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

    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component stepSel = Vertex(slots, 3);
    stepSel.index <== oldCount;

    component infraPick = SelectSignal(slots);
    component priorBitPick = SelectSignal(slots);
    var slotBitPos = 0;
    for (var i = 0; i < slots; i++) {
        infraPick.select[i] <== stepSel.select[i];
        infraPick.values[i] <== infra.out[i];
        priorBitPick.select[i] <== stepSel.select[i];
        priorBitPick.values[i] <== priorBits.out[i];
        slotBitPos += stepSel.select[i] * (1 << i);
    }
    priorBitPick.out === 0;
    signal newMask <== oldMask + opened * slotBitPos;

    fault * (fault - 1) === 0;
    signal valid <== 1 - fault;
    opened * (opened - 1) === 0;
    opened * (1 - valid) === 0;
    (1 - valid) * sealed === 0;
    signal excuse <== fault * infraPick.out;

    component leaf = Poseidon(5);
    leaf.inputs[0] <== 206010 + oldCount;
    leaf.inputs[1] <== identity.out;
    leaf.inputs[2] <== curU;
    leaf.inputs[3] <== curV;
    leaf.inputs[4] <== leafSalt;
    opened * (leaf.out - sealed) === 0;

    component recCommit = Poseidon(5);
    recCommit.inputs[0] <== 206020 + oldCount;
    recCommit.inputs[1] <== 1;
    recCommit.inputs[2] <== fault;
    recCommit.inputs[3] <== sealed;
    recCommit.inputs[4] <== recSalt;

    component newChk = Poseidon(2);
    newChk.inputs[0] <== oldCheckpoint;
    newChk.inputs[1] <== recCommit.out;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== newChk.out;

    component oldPack = PackDualFrontier65(1);
    for (var u = 0; u < n; u++) {
        oldPack.fMin[u] <== fMinOld[u];
        oldPack.fMax[u] <== fMaxOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 206104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== oldCheckpoint;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    // ---- 1-Layer Dual Forward-Frontier Tropical Convolution (n=65, E=135) ----
    var OFFSET = 65536; // 2^16

    component vU = Vertex(n, bits); vU.index <== curU;
    component vV = Vertex(n, bits); vV.index <== curV;

    signal edgeMatch[n];
    var legalSum = 0;
    for (var u = 0; u < n; u++) {
        var allowed = 0;
        for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
            allowed += vV.select[edges[e][1]];
        }
        edgeMatch[u] <== vU.select[u] * allowed;
        legalSum += edgeMatch[u];
    }
    opened * (1 - legalSum) === 0;

    component selOldMin = SelectSignal(n);
    component selOldMax = SelectSignal(n);
    component selEffFee = SelectSignal(n);
    for (var u = 0; u < n; u++) {
        selOldMin.select[u] <== vU.select[u];
        selOldMin.values[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        selOldMax.select[u] <== vU.select[u];
        selOldMax.values[u] <== liveOld[u] * (OFFSET + fMaxOld[u]);
        selEffFee.select[u] <== vU.select[u];
        selEffFee.values[u] <== effFee[u];
    }
    component openLiveCheck = BoundedSlack(15);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldMax.out;
    openLiveCheck.right <== OFFSET;

    signal openMinEncVal <== selOldMin.out - selEffFee.out;
    signal openMaxEncVal <== selOldMax.out + selEffFee.out;
    signal openMinEnc[n];
    signal openMaxEnc[n];
    for (var v = 0; v < n; v++) {
        openMinEnc[v] <== vV.select[v] * openMinEncVal;
        openMaxEnc[v] <== vV.select[v] * openMaxEncVal;
    }

    signal unwaivedFee[n];
    signal srcMinEnc[n];
    signal srcMaxEnc[n];
    for (var u = 0; u < n; u++) {
        unwaivedFee[u] <== (1 - excuse) * effFee[u];
        srcMinEnc[u] <== liveOld[u] * (OFFSET - fMinOld[u] - unwaivedFee[u]);
        srcMaxEnc[u] <== liveOld[u] * (OFFSET + fMaxOld[u] + unwaivedFee[u]);
    }

    component inMinMax[nInMaxOps];
    component inMaxMax[nInMaxOps];
    signal unopenMinEnc[n];
    signal unopenMaxEnc[n];
    var opIdx = 0;
    for (var v = 0; v < n; v++) {
        var startE = inOffsets[v];
        var endE = inOffsets[v + 1];
        var deg = endE - startE;
        if (deg == 0) {
            unopenMinEnc[v] <== 0;
            unopenMaxEnc[v] <== 0;
        } else if (deg == 1) {
            unopenMinEnc[v] <== srcMinEnc[inEdges[startE][0]];
            unopenMaxEnc[v] <== srcMaxEnc[inEdges[startE][0]];
        } else {
            for (var j = 1; j < deg; j++) {
                inMinMax[opIdx] = Max2(17);
                inMinMax[opIdx].a <== (j == 1) ? srcMinEnc[inEdges[startE][0]] : inMinMax[opIdx - 1].out;
                inMinMax[opIdx].b <== srcMinEnc[inEdges[startE + j][0]];

                inMaxMax[opIdx] = Max2(17);
                inMaxMax[opIdx].a <== (j == 1) ? srcMaxEnc[inEdges[startE][0]] : inMaxMax[opIdx - 1].out;
                inMaxMax[opIdx].b <== srcMaxEnc[inEdges[startE + j][0]];
                opIdx += 1;
            }
            unopenMinEnc[v] <== inMinMax[opIdx - 1].out;
            unopenMaxEnc[v] <== inMaxMax[opIdx - 1].out;
        }
    }
    assert(opIdx == nInMaxOps);

    signal encMinNew[n];
    signal encMaxNew[n];
    signal liveNew[n];
    signal fMinNew[n];
    signal fMaxNew[n];
    signal sufLargeDelta[n];
    signal sufTrailerDelta[n];
    signal nextSuf[n];
    signal termBound[n];
    component termSlack[n];
    component minLeMax[n];
    for (var v = 0; v < n; v++) {
        encMinNew[v] <== unopenMinEnc[v] + opened * (openMinEnc[v] - unopenMinEnc[v]);
        encMaxNew[v] <== unopenMaxEnc[v] + opened * (openMaxEnc[v] - unopenMaxEnc[v]);
        liveNew[v] <-- (encMaxNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fMinNew[v] <== liveNew[v] * OFFSET - encMinNew[v];
        fMaxNew[v] <== encMaxNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fMinNew[v] === 0;
        (1 - liveNew[v]) * fMaxNew[v] === 0;

        var s0 = 0; var s1 = 0; var s2 = 0;
        for (var i = 0; i < slots; i++) {
            s0 += stepSel.select[i] * suffixMax[0][i + 1][v];
            s1 += stepSel.select[i] * suffixMax[1][i + 1][v];
            s2 += stepSel.select[i] * suffixMax[2][i + 1][v];
        }
        sufLargeDelta[v] <== isLarge * (s1 - s0);
        sufTrailerDelta[v] <== isTrailer * (s2 - s0);
        nextSuf[v] <== s0 + sufLargeDelta[v] + sufTrailerDelta[v];
        termBound[v] <== fMaxNew[v] + nextSuf[v];

        termSlack[v] = BoundedSlack(15);
        termSlack[v].enable <== liveNew[v];
        termSlack[v].left <== upper;
        termSlack[v].right <== termBound[v];

        minLeMax[v] = BoundedSlack(15);
        minLeMax[v].enable <== liveNew[v];
        minLeMax[v].left <== fMaxNew[v];
        minLeMax[v].right <== fMinNew[v];
    }

    component vArg = Vertex(n, bits); vArg.index <== argMaxV;
    component selArgLive = SelectSignal(n);
    component selArgTerm = SelectSignal(n);
    for (var v = 0; v < n; v++) {
        selArgLive.select[v] <== vArg.select[v]; selArgLive.values[v] <== liveNew[v];
        selArgTerm.select[v] <== vArg.select[v]; selArgTerm.values[v] <== termBound[v];
    }
    selArgLive.out === 1;
    selArgTerm.out === upper;

    component newPack = PackDualFrontier65(0);
    for (var v = 0; v < n; v++) {
        newPack.fMin[v] <== fMinNew[v];
        newPack.fMax[v] <== fMaxNew[v];
        newPack.live[v] <== liveNew[v];
    }
    signal newRefund <== oldRefund + refundDelta;
    component next = Poseidon(11);
    next.inputs[0] <== 206104;
    next.inputs[1] <== identity.out;
    next.inputs[2] <== revision + 1;
    next.inputs[3] <== newMask;
    next.inputs[4] <== oldCount + 1;
    next.inputs[5] <== upper;
    next.inputs[6] <== newRefund;
    next.inputs[7] <== newBlinding;
    next.inputs[8] <== newSalt;
    next.inputs[9] <== newChk.out;
    next.inputs[10] <== newPack.commit;
    next.out === nextState;

    component amt[6];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== deposit - upper - newRefund;
}

// ============================================================================
// 5. RomePoolFastCloseV6 (13 public wires)
//    Single-proof Zero-Residual-Leak Fast-Close from Poseidon(11) prevState:
//    all n slots opened, M_infra==0, lowerBound===Q, disputeGap===0, refundDelta===0,
//    private solvency D - Q - oldRefund >= 0.
// ============================================================================
template RomePoolFastCloseV6(slots, cellX, cellY, rateExactGrid, shortCap, longCap, tag) {
    // Public inputs (13): identical layout to RomePoolDisputeCloseLUV6!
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
    signal input lowerBound;
    signal input disputeGap;

    // Private inputs
    signal input oldBlinding;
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

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    component qRef = QuadEqual(); qRef.a <== refundDelta; qRef.b <== 0;
    component qGap = QuadEqual(); qGap.a <== disputeGap; qGap.b <== 0;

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
    anc.pub[10] <== refundDelta;
    anc.pub[11] <== lowerBound;
    anc.pub[12] <== disputeGap;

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

    component revRange = Num2Bits(32);
    revRange.in <== revision;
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
    signal accrued[slots + 1];
    accrued[0] <== 0;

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
        accrued[i + 1] <== accrued[i] + pathOpenFee[i];
    }

    component qLb = QuadEqual();
    qLb.a <== lowerBound;
    qLb.b <== accrued[slots];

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

    component counts[2];
    counts[0] = Num2Bits(4); counts[0].in <== oldCount;
    counts[1] = Num2Bits(4); counts[1].in <== slots - oldCount;

    // Singleton dual frontier at oldCount for Poseidon(11) prevState
    component oldBoundary = Vertex(slots + 1, 4);
    oldBoundary.index <== oldCount;
    signal oldAccTerm[slots + 1];
    var oldAccSum = 0;
    for (var k = 0; k <= slots; k++) {
        oldAccTerm[k] <== oldBoundary.select[k] * accrued[k];
        oldAccSum += oldAccTerm[k];
    }
    signal oldAccrued <== oldAccSum;

    signal oldSelXTerm[slots + 1][20];
    signal oldSelYTerm[slots + 1][20];
    signal oldSelX[20];
    signal oldSelY[20];
    for (var c = 0; c < 20; c++) {
        var sx = 0;
        var sy = 0;
        for (var k = 0; k <= slots; k++) {
            oldSelXTerm[k][c] <== oldBoundary.select[k] * path[k].selX[c];
            oldSelYTerm[k][c] <== oldBoundary.select[k] * path[k].selY[c];
            sx += oldSelXTerm[k][c];
            sy += oldSelYTerm[k][c];
        }
        oldSelX[c] <== sx;
        oldSelY[c] <== sy;
    }
    signal oldLive[396];
    signal oldF[396];
    for (var u = 0; u < 396; u++) {
        oldLive[u] <== oldSelY[cellY[u]] * oldSelX[cellX[u]];
        oldF[u] <== oldLive[u] * oldAccrued;
    }
    component oldPack = PackDualFrontier396(0);
    for (var u = 0; u < 396; u++) {
        oldPack.fMin[u] <== oldF[u];
        oldPack.fMax[u] <== oldF[u];
        oldPack.live[u] <== oldLive[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 205104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== previousCheckpoint.digest;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 205401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== (1 << slots) - 1;
    terminal.inputs[4] <== checkpoint[slots - 1].out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;

    // Zero-Residual private solvency: D - Q - oldRefund >= 0 (no refund residual leaked!)
    component amounts[6];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== lowerBound;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - lowerBound;
    amounts[5] = Num2Bits(32); amounts[5].in <== deposit - lowerBound - oldRefund;
}

// ============================================================================
// 6. TaiwanPoolFastCloseV6 (14 public wires)
// ============================================================================
template TaiwanPoolFastCloseV6(n, bits, slots, E, edges, outOffsets, feeSmall, feeLarge, feeTrailer, profileTag) {
    // Public inputs (14): identical layout to TaiwanPoolDisputeCloseLUV6!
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
    signal input lowerBound;
    signal input disputeGap;

    // Private inputs
    signal input oldBlinding;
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

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== profileTag;
    component qRef = QuadEqual(); qRef.a <== refundDelta; qRef.b <== 0;
    component qGap = QuadEqual(); qGap.a <== disputeGap; qGap.b <== 0;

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
    anc.pub[11] <== refundDelta;
    anc.pub[12] <== lowerBound;
    anc.pub[13] <== disputeGap;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    signal effFee[n];
    for (var u = 0; u < n; u++) {
        effFee[u] <== feeSmall[u]
            + isLarge * (feeLarge[u] - feeSmall[u])
            + isTrailer * (feeTrailer[u] - feeSmall[u]);
    }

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
    component selFee[slots];
    signal edgeSourceMatch[slots][n];
    signal accrued[slots + 1];
    accrued[0] <== 0;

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

        selFee[i] = SelectSignal(n);
        for (var u = 0; u < n; u++) {
            selFee[i].select[u] <== path[i].select[u];
            selFee[i].values[u] <== effFee[u];
        }
        accrued[i + 1] <== accrued[i] + selFee[i].out;
    }

    component qLb = QuadEqual();
    qLb.a <== lowerBound;
    qLb.b <== accrued[slots];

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

    component cnt0 = Num2Bits(4); cnt0.in <== oldCount;
    component cntDiff = Num2Bits(4); cntDiff.in <== slots - oldCount;

    component oldBoundary = Vertex(slots + 1, 4);
    oldBoundary.index <== oldCount;
    signal oldAccTerm[slots + 1];
    var oldAccSum = 0;
    for (var k = 0; k <= slots; k++) {
        oldAccTerm[k] <== oldBoundary.select[k] * accrued[k];
        oldAccSum += oldAccTerm[k];
    }
    signal oldAccrued <== oldAccSum;

    signal oldLiveTerm[slots + 1][n];
    signal oldLive[n];
    signal oldF[n];
    for (var u = 0; u < n; u++) {
        var lv = 0;
        for (var k = 0; k <= slots; k++) {
            oldLiveTerm[k][u] <== oldBoundary.select[k] * path[k].select[u];
            lv += oldLiveTerm[k][u];
        }
        oldLive[u] <== lv;
        oldF[u] <== oldLive[u] * oldAccrued;
    }
    component oldPack = PackDualFrontier65(0);
    for (var u = 0; u < n; u++) {
        oldPack.fMin[u] <== oldF[u];
        oldPack.fMax[u] <== oldF[u];
        oldPack.live[u] <== oldLive[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 206104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== previousCheckpoint.digest;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 206401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== (1 << slots) - 1;
    terminal.inputs[4] <== checkpoint[slots - 1].out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;

    component amt[6];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== lowerBound;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - lowerBound;
    amt[5] = Num2Bits(32); amt[5].in <== deposit - lowerBound - oldRefund;
}

// ============================================================================
// 7. RomePoolDisputeCloseLUV6 (13 public wires)
//    Authenticated single-proof Zero-Residual Dual-[L_*, U^*] Pool-Close
//    across terminal step (slots-1 -> slots) from Poseidon(11) prevState.
// ============================================================================
template RomePoolDisputeCloseLUV6(slots, cellX, cellY, sink, rateUpperLast, rateExactGridLast,
                                  shortCap, longCap, tag) {
    // Public inputs (13): identical layout to RomePoolFastCloseV6!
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
    signal input lowerBound;
    signal input disputeGap;

    // Private inputs
    signal input oldBlinding;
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
    signal input oldCheckpoint;
    signal input newSalt;

    signal input fMinOld[396];
    signal input fMaxOld[396];
    signal input liveOld[396];

    signal input fault;
    signal input isLongGap;
    signal input cap;
    signal input sealed;
    signal input recSalt;
    signal input opened;
    signal input measured;
    signal input leafSalt;
    signal input curU;
    signal input curV;

    signal input argMinV;
    signal input argMaxV;

    var LAST = slots - 1;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    component qRef = QuadEqual(); qRef.a <== refundDelta; qRef.b <== 0;
    oldCount === LAST;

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
    anc.pub[10] <== refundDelta;
    anc.pub[11] <== lowerBound;
    anc.pub[12] <== disputeGap;

    signal upper <== lowerBound + disputeGap;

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

    component revRange = Num2Bits(32);
    revRange.in <== revision;
    component infra = Num2Bits(slots + 1);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    priorBits.out[LAST] === 0;
    var oldOpenCount = 0;
    for (var i = 0; i < slots; i++) {
        oldOpenCount += priorBits.out[i];
    }
    signal newMask <== oldMask + opened * (1 << LAST);

    fault * (fault - 1) === 0;
    signal valid <== 1 - fault;
    opened * (opened - 1) === 0;
    opened * (1 - valid) === 0;
    isLongGap * (isLongGap - 1) === 0;
    (1 - valid) * (1 - isLongGap) === 0;
    (1 - valid) * (cap - longCap) === 0;
    (1 - valid) * sealed === 0;
    signal excuse <== fault * infra.out[LAST];
    signal paidCap <== (1 - excuse) * cap;

    component capRange = Num2Bits(9);
    capRange.in <== cap;
    component capWithinTier = Num2Bits(9);
    capWithinTier.in <== shortCap + (longCap - shortCap) * isLongGap - cap;
    component dWithinCap = Num2Bits(9);
    dWithinCap.in <== cap - measured;
    (1 - opened) * measured === 0;
    component dRange = Num2Bits(9);
    dRange.in <== measured;

    component gU = Grid2DVertexRome(); gU.index <== curU;
    component gV = Grid2DVertexRome(); gV.index <== curV;

    signal openShort <== opened * (1 - isLongGap);
    component xNear = Num2Bits(2);
    component yNear = Num2Bits(2);
    xNear.in <== openShort * (1 + gV.x - gU.x);
    yNear.in <== openShort * (1 + gV.y - gU.y);
    xNear.out[0] * xNear.out[1] === 0;
    yNear.out[0] * yNear.out[1] === 0;
    signal openSink <== opened * gU.isSink;
    openSink * (curV - curU) === 0;

    component leaf = Poseidon(6);
    leaf.inputs[0] <== 205010 + LAST;
    leaf.inputs[1] <== identity.out;
    leaf.inputs[2] <== curU;
    leaf.inputs[3] <== curV;
    leaf.inputs[4] <== measured;
    leaf.inputs[5] <== leafSalt;
    opened * (leaf.out - sealed) === 0;

    component recCommit = Poseidon(7);
    recCommit.inputs[0] <== 205020 + LAST;
    recCommit.inputs[1] <== 1;
    recCommit.inputs[2] <== fault;
    recCommit.inputs[3] <== isLongGap;
    recCommit.inputs[4] <== cap;
    recCommit.inputs[5] <== sealed;
    recCommit.inputs[6] <== recSalt;

    component newChk = Poseidon(2);
    newChk.inputs[0] <== oldCheckpoint;
    newChk.inputs[1] <== recCommit.out;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== newChk.out;

    component oldPack = PackDualFrontier396(1);
    for (var u = 0; u < 396; u++) {
        oldPack.fMin[u] <== fMinOld[u];
        oldPack.fMax[u] <== fMaxOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 205104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== LAST;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== oldCheckpoint;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    // ---- Terminal 1-Layer Dual Forward-Frontier Tropical Convolution ----
    var OFFSET = 524288; // 2^19

    signal encMinOld[396];
    signal encMaxOld[396];
    for (var u = 0; u < 396; u++) {
        encMinOld[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        encMaxOld[u] <== liveOld[u] * (OFFSET + fMaxOld[u]);
    }
    component selOldMinU = SelectGrid2D396(cellX, cellY);
    component selOldMaxU = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        selOldMinU.selX[c] <== gU.selX[c]; selOldMinU.selY[c] <== gU.selY[c];
        selOldMaxU.selX[c] <== gU.selX[c]; selOldMaxU.selY[c] <== gU.selY[c];
    }
    for (var u = 0; u < 396; u++) {
        selOldMinU.values[u] <== encMinOld[u];
        selOldMaxU.values[u] <== encMaxOld[u];
    }
    component openLiveCheck = BoundedSlack(18);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldMaxU.out;
    openLiveCheck.right <== OFFSET;

    // Single Lookup2D20 for known terminal slot LAST!
    component rateLook = Lookup2D20(rateExactGridLast);
    for (var c = 0; c < 20; c++) {
        rateLook.selX[c] <== gU.selX[c];
        rateLook.selY[c] <== gU.selY[c];
    }
    signal openFee <== measured * rateLook.out;
    signal openMinVal <== selOldMinU.out - openFee;
    signal openMaxVal <== selOldMaxU.out + openFee;

    signal isCurV[396];
    signal openMinEnc[396];
    signal openMaxEnc[396];
    for (var v = 0; v < 396; v++) {
        isCurV[v] <== gV.selY[cellY[v]] * gV.selX[cellX[v]];
        openMinEnc[v] <== isCurV[v] * openMinVal;
        openMaxEnc[v] <== isCurV[v] * openMaxVal;
    }

    signal srcMinEnc[396];
    signal srcMaxEnc[396];
    for (var u = 0; u < 396; u++) {
        srcMinEnc[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        srcMaxEnc[u] <== liveOld[u] * (OFFSET + fMaxOld[u] + paidCap * rateUpperLast[u]);
    }

    var gridCell[20][20];
    for (var r = 0; r < 20; r++) {
        for (var c = 0; c < 20; c++) { gridCell[r][c] = -1; }
    }
    for (var u = 0; u < 396; u++) {
        if (sink[u] == 0) { gridCell[cellY[u]][cellX[u]] = u; }
    }

    component rowMin[20]; component rowMax[20];
    for (var r = 0; r < 20; r++) {
        rowMin[r] = SlidingMax3Len20(20);
        rowMax[r] = SlidingMax3Len20(20);
        for (var c = 0; c < 20; c++) {
            if (gridCell[r][c] >= 0) {
                rowMin[r].in[c] <== srcMinEnc[gridCell[r][c]];
                rowMax[r].in[c] <== srcMaxEnc[gridCell[r][c]];
            } else {
                rowMin[r].in[c] <== 0;
                rowMax[r].in[c] <== 0;
            }
        }
    }
    component colMin[20]; component colMax[20];
    for (var c = 0; c < 20; c++) {
        colMin[c] = SlidingMax3Len20(20);
        colMax[c] = SlidingMax3Len20(20);
        for (var r = 0; r < 20; r++) {
            colMin[c].in[r] <== rowMin[r].out[c];
            colMax[c].in[r] <== rowMax[r].out[c];
        }
    }
    var coverCenters[7] = [1, 4, 7, 10, 13, 16, 18];
    component cliqueMin = MaxArray(49, 20);
    component cliqueMax = MaxArray(49, 20);
    for (var ir = 0; ir < 7; ir++) {
        for (var ic = 0; ic < 7; ic++) {
            cliqueMin.in[ir * 7 + ic] <== colMin[coverCenters[ic]].out[coverCenters[ir]];
            cliqueMax.in[ir * 7 + ic] <== colMax[coverCenters[ic]].out[coverCenters[ir]];
        }
    }

    signal nonSinkMin[396]; signal unopenMinEnc[396];
    signal nonSinkMax[396]; signal unopenMaxEnc[396];
    component sinkMinM[2]; component sinkMaxM[2];
    var sIdx = 0;
    for (var v = 0; v < 396; v++) {
        var bm = colMin[cellX[v]].out[cellY[v]];
        var bx = colMax[cellX[v]].out[cellY[v]];
        nonSinkMin[v] <== bm + isLongGap * (cliqueMin.out - bm);
        nonSinkMax[v] <== bx + isLongGap * (cliqueMax.out - bx);
        if (sink[v] == 1) {
            sinkMinM[sIdx] = Max2(20); sinkMinM[sIdx].a <== nonSinkMin[v]; sinkMinM[sIdx].b <== srcMinEnc[v];
            unopenMinEnc[v] <== sinkMinM[sIdx].out;
            sinkMaxM[sIdx] = Max2(20); sinkMaxM[sIdx].a <== nonSinkMax[v]; sinkMaxM[sIdx].b <== srcMaxEnc[v];
            unopenMaxEnc[v] <== sinkMaxM[sIdx].out;
            sIdx += 1;
        } else {
            unopenMinEnc[v] <== nonSinkMin[v];
            unopenMaxEnc[v] <== nonSinkMax[v];
        }
    }

    // At terminal step slots: suffixMin[slots] == 0 and suffixMax[slots] == 0 identically!
    signal encMinNew[396]; signal encMaxNew[396];
    signal liveNew[396];
    signal fMinNew[396]; signal fMaxNew[396];
    component slackMin[396]; component slackMax[396];
    for (var v = 0; v < 396; v++) {
        encMinNew[v] <== unopenMinEnc[v] + opened * (openMinEnc[v] - unopenMinEnc[v]);
        encMaxNew[v] <== unopenMaxEnc[v] + opened * (openMaxEnc[v] - unopenMaxEnc[v]);
        liveNew[v] <-- (encMaxNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fMinNew[v] <== liveNew[v] * OFFSET - encMinNew[v];
        fMaxNew[v] <== encMaxNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fMinNew[v] === 0;
        (1 - liveNew[v]) * fMaxNew[v] === 0;

        slackMin[v] = BoundedSlack(18);
        slackMin[v].enable <== liveNew[v];
        slackMin[v].left <== fMinNew[v];
        slackMin[v].right <== lowerBound;

        slackMax[v] = BoundedSlack(18);
        slackMax[v].enable <== liveNew[v];
        slackMax[v].left <== upper;
        slackMax[v].right <== fMaxNew[v];
    }

    // Primal attainment witnesses for BOTH L_* and U^*
    component gArgMin = Grid2DVertexRome(); gArgMin.index <== argMinV;
    component gArgMax = Grid2DVertexRome(); gArgMax.index <== argMaxV;
    component sMinL = SelectGrid2D396(cellX, cellY); component sMinT = SelectGrid2D396(cellX, cellY);
    component sMaxL = SelectGrid2D396(cellX, cellY); component sMaxT = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        sMinL.selX[c] <== gArgMin.selX[c]; sMinL.selY[c] <== gArgMin.selY[c];
        sMinT.selX[c] <== gArgMin.selX[c]; sMinT.selY[c] <== gArgMin.selY[c];
        sMaxL.selX[c] <== gArgMax.selX[c]; sMaxL.selY[c] <== gArgMax.selY[c];
        sMaxT.selX[c] <== gArgMax.selX[c]; sMaxT.selY[c] <== gArgMax.selY[c];
    }
    for (var v = 0; v < 396; v++) {
        sMinL.values[v] <== liveNew[v]; sMinT.values[v] <== fMinNew[v];
        sMaxL.values[v] <== liveNew[v]; sMaxT.values[v] <== fMaxNew[v];
    }
    sMinL.out === 1; sMinT.out === lowerBound;
    sMaxL.out === 1; sMaxT.out === upper;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 205401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== newMask;
    terminal.inputs[4] <== newChk.out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;
    infra.out[slots] * (slots - (oldOpenCount + opened)) === 0;

    // Zero-Residual private solvency: D - U^* - oldRefund >= 0, disputeGap >= 0
    component amounts[8];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== lowerBound;
    amounts[4] = Num2Bits(18); amounts[4].in <== disputeGap;
    amounts[5] = Num2Bits(18); amounts[5].in <== upper;
    amounts[6] = Num2Bits(32); amounts[6].in <== oldUpper - upper;
    amounts[7] = Num2Bits(32); amounts[7].in <== deposit - upper - oldRefund;
}

// ============================================================================
// 8. TaiwanPoolDisputeCloseLUV6 (14 public wires)
// ============================================================================
template TaiwanPoolDisputeCloseLUV6(n, bits, slots, E, edges, outOffsets, inEdges, inOffsets, nInMaxOps,
                                    feeSmall, feeLarge, feeTrailer, profileTag) {
    // Public inputs (14): identical layout to TaiwanPoolFastCloseV6!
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
    signal input lowerBound;
    signal input disputeGap;

    // Private inputs
    signal input oldBlinding;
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
    signal input oldCheckpoint;
    signal input newSalt;

    signal input fMinOld[n];
    signal input fMaxOld[n];
    signal input liveOld[n];

    signal input fault;
    signal input sealed;
    signal input recSalt;
    signal input opened;
    signal input leafSalt;
    signal input curU;
    signal input curV;

    signal input argMinV;
    signal input argMaxV;

    var LAST = slots - 1;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 2;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== profileTag;
    component qRef = QuadEqual(); qRef.a <== refundDelta; qRef.b <== 0;
    oldCount === LAST;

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
    anc.pub[11] <== refundDelta;
    anc.pub[12] <== lowerBound;
    anc.pub[13] <== disputeGap;

    signal upper <== lowerBound + disputeGap;

    signal isLarge;
    signal isTrailer;
    isLarge <-- (vehClass == 1) ? 1 : 0;
    isTrailer <-- (vehClass == 2) ? 1 : 0;
    isLarge * (isLarge - 1) === 0;
    isTrailer * (isTrailer - 1) === 0;
    isLarge * isTrailer === 0;
    vehClass === isLarge + 2 * isTrailer;

    signal effFee[n];
    for (var u = 0; u < n; u++) {
        effFee[u] <== feeSmall[u]
            + isLarge * (feeLarge[u] - feeSmall[u])
            + isTrailer * (feeTrailer[u] - feeSmall[u]);
    }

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

    component revRange = Num2Bits(32);
    revRange.in <== revision;
    component infra = Num2Bits(slots + 1);
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    priorBits.out[LAST] === 0;
    var oldOpenCount = 0;
    for (var i = 0; i < slots; i++) {
        oldOpenCount += priorBits.out[i];
    }
    signal newMask <== oldMask + opened * (1 << LAST);

    fault * (fault - 1) === 0;
    signal valid <== 1 - fault;
    opened * (opened - 1) === 0;
    opened * (1 - valid) === 0;
    (1 - valid) * sealed === 0;
    signal excuse <== fault * infra.out[LAST];

    component leaf = Poseidon(5);
    leaf.inputs[0] <== 206010 + LAST;
    leaf.inputs[1] <== identity.out;
    leaf.inputs[2] <== curU;
    leaf.inputs[3] <== curV;
    leaf.inputs[4] <== leafSalt;
    opened * (leaf.out - sealed) === 0;

    component recCommit = Poseidon(5);
    recCommit.inputs[0] <== 206020 + LAST;
    recCommit.inputs[1] <== 1;
    recCommit.inputs[2] <== fault;
    recCommit.inputs[3] <== sealed;
    recCommit.inputs[4] <== recSalt;

    component newChk = Poseidon(2);
    newChk.inputs[0] <== oldCheckpoint;
    newChk.inputs[1] <== recCommit.out;

    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== newChk.out;

    component oldPack = PackDualFrontier65(1);
    for (var u = 0; u < n; u++) {
        oldPack.fMin[u] <== fMinOld[u];
        oldPack.fMax[u] <== fMaxOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 206104;
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== LAST;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldBlinding;
    prior.inputs[8] <== oldSalt;
    prior.inputs[9] <== oldCheckpoint;
    prior.inputs[10] <== oldPack.commit;
    prior.out === prevState;

    var OFFSET = 65536; // 2^16

    component vU = Vertex(n, bits); vU.index <== curU;
    component vV = Vertex(n, bits); vV.index <== curV;

    signal edgeMatch[n];
    var legalSum = 0;
    for (var u = 0; u < n; u++) {
        var allowed = 0;
        for (var e = outOffsets[u]; e < outOffsets[u + 1]; e++) {
            allowed += vV.select[edges[e][1]];
        }
        edgeMatch[u] <== vU.select[u] * allowed;
        legalSum += edgeMatch[u];
    }
    opened * (1 - legalSum) === 0;

    component selOldMin = SelectSignal(n);
    component selOldMax = SelectSignal(n);
    component selEffFee = SelectSignal(n);
    for (var u = 0; u < n; u++) {
        selOldMin.select[u] <== vU.select[u];
        selOldMin.values[u] <== liveOld[u] * (OFFSET - fMinOld[u]);
        selOldMax.select[u] <== vU.select[u];
        selOldMax.values[u] <== liveOld[u] * (OFFSET + fMaxOld[u]);
        selEffFee.select[u] <== vU.select[u];
        selEffFee.values[u] <== effFee[u];
    }
    component openLiveCheck = BoundedSlack(15);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldMax.out;
    openLiveCheck.right <== OFFSET;

    signal openMinEncVal <== selOldMin.out - selEffFee.out;
    signal openMaxEncVal <== selOldMax.out + selEffFee.out;
    signal openMinEnc[n];
    signal openMaxEnc[n];
    for (var v = 0; v < n; v++) {
        openMinEnc[v] <== vV.select[v] * openMinEncVal;
        openMaxEnc[v] <== vV.select[v] * openMaxEncVal;
    }

    signal unwaivedFee[n];
    signal srcMinEnc[n];
    signal srcMaxEnc[n];
    for (var u = 0; u < n; u++) {
        unwaivedFee[u] <== (1 - excuse) * effFee[u];
        srcMinEnc[u] <== liveOld[u] * (OFFSET - fMinOld[u] - unwaivedFee[u]);
        srcMaxEnc[u] <== liveOld[u] * (OFFSET + fMaxOld[u] + unwaivedFee[u]);
    }

    component inMinMax[nInMaxOps];
    component inMaxMax[nInMaxOps];
    signal unopenMinEnc[n];
    signal unopenMaxEnc[n];
    var opIdx = 0;
    for (var v = 0; v < n; v++) {
        var startE = inOffsets[v];
        var endE = inOffsets[v + 1];
        var deg = endE - startE;
        if (deg == 0) {
            unopenMinEnc[v] <== 0;
            unopenMaxEnc[v] <== 0;
        } else if (deg == 1) {
            unopenMinEnc[v] <== srcMinEnc[inEdges[startE][0]];
            unopenMaxEnc[v] <== srcMaxEnc[inEdges[startE][0]];
        } else {
            for (var j = 1; j < deg; j++) {
                inMinMax[opIdx] = Max2(17);
                inMinMax[opIdx].a <== (j == 1) ? srcMinEnc[inEdges[startE][0]] : inMinMax[opIdx - 1].out;
                inMinMax[opIdx].b <== srcMinEnc[inEdges[startE + j][0]];

                inMaxMax[opIdx] = Max2(17);
                inMaxMax[opIdx].a <== (j == 1) ? srcMaxEnc[inEdges[startE][0]] : inMaxMax[opIdx - 1].out;
                inMaxMax[opIdx].b <== srcMaxEnc[inEdges[startE + j][0]];
                opIdx += 1;
            }
            unopenMinEnc[v] <== inMinMax[opIdx - 1].out;
            unopenMaxEnc[v] <== inMaxMax[opIdx - 1].out;
        }
    }
    assert(opIdx == nInMaxOps);

    signal encMinNew[n];
    signal encMaxNew[n];
    signal liveNew[n];
    signal fMinNew[n];
    signal fMaxNew[n];
    component slackMin[n];
    component slackMax[n];
    for (var v = 0; v < n; v++) {
        encMinNew[v] <== unopenMinEnc[v] + opened * (openMinEnc[v] - unopenMinEnc[v]);
        encMaxNew[v] <== unopenMaxEnc[v] + opened * (openMaxEnc[v] - unopenMaxEnc[v]);
        liveNew[v] <-- (encMaxNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fMinNew[v] <== liveNew[v] * OFFSET - encMinNew[v];
        fMaxNew[v] <== encMaxNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fMinNew[v] === 0;
        (1 - liveNew[v]) * fMaxNew[v] === 0;

        slackMin[v] = BoundedSlack(15);
        slackMin[v].enable <== liveNew[v];
        slackMin[v].left <== fMinNew[v];
        slackMin[v].right <== lowerBound;

        slackMax[v] = BoundedSlack(15);
        slackMax[v].enable <== liveNew[v];
        slackMax[v].left <== upper;
        slackMax[v].right <== fMaxNew[v];
    }

    component vArgMin = Vertex(n, bits); vArgMin.index <== argMinV;
    component vArgMax = Vertex(n, bits); vArgMax.index <== argMaxV;
    component sMinL = SelectSignal(n); component sMinT = SelectSignal(n);
    component sMaxL = SelectSignal(n); component sMaxT = SelectSignal(n);
    for (var v = 0; v < n; v++) {
        sMinL.select[v] <== vArgMin.select[v]; sMinL.values[v] <== liveNew[v];
        sMinT.select[v] <== vArgMin.select[v]; sMinT.values[v] <== fMinNew[v];
        sMaxL.select[v] <== vArgMax.select[v]; sMaxL.values[v] <== liveNew[v];
        sMaxT.select[v] <== vArgMax.select[v]; sMaxT.values[v] <== fMaxNew[v];
    }
    sMinL.out === 1; sMinT.out === lowerBound;
    sMaxL.out === 1; sMaxT.out === upper;

    component terminal = Poseidon(6);
    terminal.inputs[0] <== 206401;
    terminal.inputs[1] <== identity.out;
    terminal.inputs[2] <== revision + 1;
    terminal.inputs[3] <== newMask;
    terminal.inputs[4] <== newChk.out;
    terminal.inputs[5] <== newSalt;
    terminal.out === nextState;
    infra.out[slots] * (slots - (oldOpenCount + opened)) === 0;

    component amt[8];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== lowerBound;
    amt[4] = Num2Bits(15); amt[4].in <== disputeGap;
    amt[5] = Num2Bits(15); amt[5].in <== upper;
    amt[6] = Num2Bits(32); amt[6].in <== oldUpper - upper;
    amt[7] = Num2Bits(32); amt[7].in <== deposit - upper - oldRefund;
}
