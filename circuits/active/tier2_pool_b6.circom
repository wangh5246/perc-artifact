pragma circom 2.1.9;

include "bitify.circom";
include "poseidon.circom";
include "eddsaposeidon.circom";
include "potential.circom";
include "agm_anchor.circom";
include "grid2d_vertex.circom";
include "tropical_b1.circom";
include "pedersen_b6.circom";

// Exact addition modulo BabyJubJub prime subgroup order l = BJ_SUBORDER:
//   0 <= a, b < l  =>  a + b < 2*l < FIELD_P/4 (never overflows BN254 Fr)
//   out = (a + b) mod l, with strict canonical range checks 0 <= a, b, out < l.
template ModAddBJSuborder() {
    signal input a;
    signal input b;
    signal output out;

    var L = 2736030358979909402780800718157159386076813972158567259200215660948447373041;

    component aBits = Num2Bits(251); aBits.in <== a;
    component aLt = Num2Bits(251);   aLt.in <== L - 1 - a;
    component bLt = Num2Bits(251);   bLt.in <== L - 1 - b; // bBits already checked by PedersenCommitB6

    signal wrap;
    wrap <-- (a + b >= L) ? 1 : 0;
    wrap * (wrap - 1) === 0;

    out <== a + b - wrap * L;
    component outBits = Num2Bits(251); outBits.in <== out;
    component outLt = Num2Bits(251);   outLt.in <== L - 1 - out;
}

// Round-2 (v5): Rome Tier-2 Forward-Frontier Tropical Automaton + BabyJubJub Pedersen Pool-Update.
// Combines B1 single-layer forward tropical frontier (M_infra != 0 outage mask, exact frontier U*)
// with B6 BabyJubJub Pedersen commitment C_delta = deltaR * G + delta_r * H (deltaR >= 0 cover frames)
// and hidden cumulative (R_k, r_k) bound in Poseidon(11) state commitments (domain 205104).
template RomeTier2PoolUpdateB6(slots, cellX, cellY, sink, rateExact, rateUpper, rateExactGrid,
                               shortCap, longCap, tag, suffixMax) {
    // Public inputs (13): matches rome_pedersen_pool_update_b6 wire order verbatim!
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

    // Private inputs: hidden pool release & blinding + OBU auth & predecessor state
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

    // Private inputs: predecessor frontier (f_k, live_k)
    signal input fOld[396];
    signal input liveOld[396];

    // Private inputs: current slot k = oldCount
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

    // Private inputs: primal attainment witness & exact coupled upper bound U*
    signal input argMaxV;
    signal input upper;

    component qRel = QuadEqual(); qRel.a <== relTag; qRel.b <== 1;
    component qProf = QuadEqual(); qProf.a <== profile; qProf.b <== tag;
    component qChg = QuadEqual(); qChg.a <== charge; qChg.b <== 0;

    // B3 AGMAnchor(13) for --O2 raw+padded QAP full-rank & 0-intersection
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

    // B6 BabyJubJub Pedersen commitment C_delta = refundDelta * G + deltaBlinding * H
    // Allows refundDelta == 0 (constant-rate cover frames!) and enforces 0 <= refundDelta < 2^32.
    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    // Cumulative hidden blinder r_{k+1} = (oldBlinding + deltaBlinding) mod BJ_SUBORDER
    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

    // Session identity & OBU key commitment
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

    // Revision range & public infra mask
    component revRange = Num2Bits(32);
    revRange.in <== revision + 1;
    component infra = Num2Bits(slots);
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    // Decode slot index k = oldCount in [0..slots-1]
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

    // Current slot k validity & checkpoint step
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

    // 2D decode curU, curV
    component gU = Grid2DVertexRome();
    gU.index <== curU;
    component gV = Grid2DVertexRome();
    gV.index <== curV;

    signal openShort <== opened * (1 - isLongGap);
    component xNear = Num2Bits(2);
    component yNear = Num2Bits(2);
    xNear.in <== openShort * (1 + gV.x - gU.x);
    yNear.in <== openShort * (1 + gV.y - gU.y);
    xNear.out[0] * xNear.out[1] === 0;
    yNear.out[0] * yNear.out[1] === 0;
    signal openSink <== opened * gU.isSink;
    openSink * (curV - curU) === 0;

    // Single-slot OBU leaf & streaming prefix checkpoint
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

    // Hardware OBU EdDSA-Poseidon signature over current prefix checkpoint
    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== Ax;
    sig.Ay <== Ay;
    sig.R8x <== R8x;
    sig.R8y <== R8y;
    sig.S <== S;
    sig.M <== newChk.out;

    // Predecessor state & frontier commitment (binding hidden oldRefund & oldBlinding)
    component oldPack = PackFrontier396(1);
    for (var u = 0; u < 396; u++) {
        oldPack.f[u] <== fOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 205104; // DOMAIN_ROME_STATE_B6_FRONTIER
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

    // ---- 1-Layer Forward-Frontier Tropical Convolution (f_k -> f_{k+1}) ----
    var OFFSET = 524288; // 2^19

    // Branch A (opened == 1): exact singleton step (curU -> curV)
    signal encOld[396];
    for (var u = 0; u < 396; u++) {
        encOld[u] <== liveOld[u] * (OFFSET + fOld[u]);
    }
    component selOldU = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        selOldU.selX[c] <== gU.selX[c];
        selOldU.selY[c] <== gU.selY[c];
    }
    for (var u = 0; u < 396; u++) {
        selOldU.values[u] <== encOld[u];
    }
    component openLiveCheck = BoundedSlack(18);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldU.out;
    openLiveCheck.right <== OFFSET;
    signal fOldAtU <== selOldU.out - OFFSET;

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
    signal openEncVal <== OFFSET + fOldAtU + openFee;

    signal isCurV[396];
    signal openEnc[396];
    for (var v = 0; v < 396; v++) {
        isCurV[v] <== gV.selY[cellY[v]] * gV.selX[cellX[v]];
        openEnc[v] <== isCurV[v] * openEncVal;
    }

    // Branch B (opened == 0): 1-layer 2D sliding max + 49-box clique max + sink self-loops
    signal stepFee[396];
    signal srcEnc[396];
    for (var u = 0; u < 396; u++) {
        var rUpper = 0;
        for (var i = 0; i < slots; i++) {
            rUpper += stepSel.select[i] * rateUpper[i][u];
        }
        stepFee[u] <== paidCap * rUpper;
        srcEnc[u] <== liveOld[u] * (OFFSET + fOld[u] + stepFee[u]);
    }

    var gridCell[20][20];
    for (var r = 0; r < 20; r++) {
        for (var c = 0; c < 20; c++) {
            gridCell[r][c] = -1;
        }
    }
    for (var u = 0; u < 396; u++) {
        if (sink[u] == 0) {
            gridCell[cellY[u]][cellX[u]] = u;
        }
    }

    component rowMax[20];
    for (var r = 0; r < 20; r++) {
        rowMax[r] = SlidingMax3Len20(20);
        for (var c = 0; c < 20; c++) {
            if (gridCell[r][c] >= 0) {
                rowMax[r].in[c] <== srcEnc[gridCell[r][c]];
            } else {
                rowMax[r].in[c] <== 0;
            }
        }
    }

    component colMax[20];
    for (var c = 0; c < 20; c++) {
        colMax[c] = SlidingMax3Len20(20);
        for (var r = 0; r < 20; r++) {
            colMax[c].in[r] <== rowMax[r].out[c];
        }
    }

    var coverCenters[7] = [1, 4, 7, 10, 13, 16, 18];
    component cliqueMax = MaxArray(49, 20);
    for (var ir = 0; ir < 7; ir++) {
        for (var ic = 0; ic < 7; ic++) {
            cliqueMax.in[ir * 7 + ic] <== colMax[coverCenters[ic]].out[coverCenters[ir]];
        }
    }
    signal cliqueHub <== cliqueMax.out;

    signal nonSinkEnc[396];
    signal unopenEnc[396];
    component sinkMerge[2];
    var sinkIdx = 0;
    for (var v = 0; v < 396; v++) {
        var bx = colMax[cellX[v]].out[cellY[v]];
        nonSinkEnc[v] <== bx + isLongGap * (cliqueHub - bx);
        if (sink[v] == 1) {
            sinkMerge[sinkIdx] = Max2(20);
            sinkMerge[sinkIdx].a <== nonSinkEnc[v];
            sinkMerge[sinkIdx].b <== srcEnc[v];
            unopenEnc[v] <== sinkMerge[sinkIdx].out;
            sinkIdx += 1;
        } else {
            unopenEnc[v] <== nonSinkEnc[v];
        }
    }

    // Select final frontier encNew[v] and extract (liveNew[v], fNew[v])
    signal encNew[396];
    signal liveNew[396];
    signal fNew[396];
    signal termBound[396];
    component termSlack[396];
    for (var v = 0; v < 396; v++) {
        encNew[v] <== unopenEnc[v] + opened * (openEnc[v] - unopenEnc[v]);
        liveNew[v] <-- (encNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fNew[v] <== encNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fNew[v] === 0;

        var nxtSuf = 0;
        for (var i = 0; i < slots; i++) {
            nxtSuf += stepSel.select[i] * suffixMax[i + 1][v];
        }
        termBound[v] <== fNew[v] + nxtSuf;

        termSlack[v] = BoundedSlack(18);
        termSlack[v].enable <== liveNew[v];
        termSlack[v].left <== upper;
        termSlack[v].right <== termBound[v];
    }

    // Primal attainment witness
    component gArg = Grid2DVertexRome();
    gArg.index <== argMaxV;
    component selArgLive = SelectGrid2D396(cellX, cellY);
    component selArgTerm = SelectGrid2D396(cellX, cellY);
    for (var c = 0; c < 20; c++) {
        selArgLive.selX[c] <== gArg.selX[c];
        selArgLive.selY[c] <== gArg.selY[c];
        selArgTerm.selX[c] <== gArg.selX[c];
        selArgTerm.selY[c] <== gArg.selY[c];
    }
    for (var v = 0; v < 396; v++) {
        selArgLive.values[v] <== liveNew[v];
        selArgTerm.values[v] <== termBound[v];
    }
    selArgLive.out === 1;
    selArgTerm.out === upper;

    // Pack next frontier & state commitment (binding hidden newRefund & newBlinding)
    component newPack = PackFrontier396(0);
    for (var v = 0; v < 396; v++) {
        newPack.f[v] <== fNew[v];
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

    // Escrow conservation: D - R_new >= U*, R_new = R_old + deltaR, deltaR >= 0 (checked by PedersenCommitB6)
    component amounts[6];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== deposit - upper - newRefund;
}

// Round-2 (v5): Taiwan M06A Tier-2 Forward-Frontier Tropical Automaton + BabyJubJub Pedersen Pool-Update.
template TaiwanTier2PoolUpdateB6(n, bits, slots, E, edges, outOffsets, inEdges, inOffsets, nInMaxOps,
                                 feeSmall, feeLarge, feeTrailer, profileTag, suffixMax) {
    // Public inputs (14): matches taiwan_pedersen_pool_update_b6 wire order verbatim!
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

    signal input fOld[n];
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

    // B6 Pedersen commitment C_delta = deltaR * G + delta_r * H (deltaR >= 0 allowed!)
    component ped = PedersenCommitB6(32);
    ped.value <== refundDelta;
    ped.blinding <== deltaBlinding;
    ped.cx === cDeltaX;
    ped.cy === cDeltaY;

    component blindAdd = ModAddBJSuborder();
    blindAdd.a <== oldBlinding;
    blindAdd.b <== deltaBlinding;
    signal newBlinding <== blindAdd.out;

    // Statutory vehicle class selector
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

    // Current slot k validity & checkpoint step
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

    // Predecessor state & frontier
    component oldPack = PackFrontier65(1);
    for (var u = 0; u < n; u++) {
        oldPack.f[u] <== fOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(11);
    prior.inputs[0] <== 206104; // DOMAIN_TAIWAN_STATE_B6_FRONTIER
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

    // ---- 1-Layer Forward-Frontier Tropical Convolution (n=65, E=135) ----
    var OFFSET = 65536; // 2^16

    component vU = Vertex(n, bits);
    vU.index <== curU;
    component vV = Vertex(n, bits);
    vV.index <== curV;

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

    component selOldEnc = SelectSignal(n);
    component selEffFee = SelectSignal(n);
    for (var u = 0; u < n; u++) {
        selOldEnc.select[u] <== vU.select[u];
        selOldEnc.values[u] <== liveOld[u] * (OFFSET + fOld[u]);
        selEffFee.select[u] <== vU.select[u];
        selEffFee.values[u] <== effFee[u];
    }
    component openLiveCheck = BoundedSlack(15);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldEnc.out;
    openLiveCheck.right <== OFFSET;
    signal openEncVal <== selOldEnc.out + selEffFee.out;
    signal openEnc[n];
    for (var v = 0; v < n; v++) {
        openEnc[v] <== vV.select[v] * openEncVal;
    }

    signal unwaivedFee[n];
    signal srcEnc[n];
    for (var u = 0; u < n; u++) {
        unwaivedFee[u] <== (1 - excuse) * effFee[u];
        srcEnc[u] <== liveOld[u] * (OFFSET + fOld[u] + unwaivedFee[u]);
    }

    component inMax[nInMaxOps];
    signal unopenEnc[n];
    var opIdx = 0;
    for (var v = 0; v < n; v++) {
        var startE = inOffsets[v];
        var endE = inOffsets[v + 1];
        var deg = endE - startE;
        if (deg == 0) {
            unopenEnc[v] <== 0;
        } else if (deg == 1) {
            unopenEnc[v] <== srcEnc[inEdges[startE][0]];
        } else {
            for (var j = 1; j < deg; j++) {
                inMax[opIdx] = Max2(17);
                inMax[opIdx].a <== (j == 1) ? srcEnc[inEdges[startE][0]] : inMax[opIdx - 1].out;
                inMax[opIdx].b <== srcEnc[inEdges[startE + j][0]];
                opIdx += 1;
            }
            unopenEnc[v] <== inMax[opIdx - 1].out;
        }
    }
    assert(opIdx == nInMaxOps);

    signal encNew[n];
    signal liveNew[n];
    signal fNew[n];
    signal sufLargeDelta[n];
    signal sufTrailerDelta[n];
    signal nextSuf[n];
    signal termBound[n];
    component termSlack[n];
    for (var v = 0; v < n; v++) {
        encNew[v] <== unopenEnc[v] + opened * (openEnc[v] - unopenEnc[v]);
        liveNew[v] <-- (encNew[v] >= OFFSET) ? 1 : 0;
        liveNew[v] * (liveNew[v] - 1) === 0;
        fNew[v] <== encNew[v] - liveNew[v] * OFFSET;
        (1 - liveNew[v]) * fNew[v] === 0;

        var s0 = 0;
        var s1 = 0;
        var s2 = 0;
        for (var i = 0; i < slots; i++) {
            s0 += stepSel.select[i] * suffixMax[0][i + 1][v];
            s1 += stepSel.select[i] * suffixMax[1][i + 1][v];
            s2 += stepSel.select[i] * suffixMax[2][i + 1][v];
        }
        sufLargeDelta[v] <== isLarge * (s1 - s0);
        sufTrailerDelta[v] <== isTrailer * (s2 - s0);
        nextSuf[v] <== s0 + sufLargeDelta[v] + sufTrailerDelta[v];
        termBound[v] <== fNew[v] + nextSuf[v];

        termSlack[v] = BoundedSlack(15);
        termSlack[v].enable <== liveNew[v];
        termSlack[v].left <== upper;
        termSlack[v].right <== termBound[v];
    }

    component vArg = Vertex(n, bits);
    vArg.index <== argMaxV;
    component selArgLive = SelectSignal(n);
    component selArgTerm = SelectSignal(n);
    for (var v = 0; v < n; v++) {
        selArgLive.select[v] <== vArg.select[v];
        selArgLive.values[v] <== liveNew[v];
        selArgTerm.select[v] <== vArg.select[v];
        selArgTerm.values[v] <== termBound[v];
    }
    selArgLive.out === 1;
    selArgTerm.out === upper;

    component newPack = PackFrontier65(0);
    for (var v = 0; v < n; v++) {
        newPack.f[v] <== fNew[v];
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
