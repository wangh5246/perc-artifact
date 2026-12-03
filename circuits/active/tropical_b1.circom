pragma circom 2.1.9;

include "bitify.circom";
include "poseidon.circom";
include "eddsaposeidon.circom";
include "potential.circom";
include "agm_anchor.circom";
include "grid2d_vertex.circom";

// Exact primal tropical maximum: out = max(a, b) for integers a, b in [0, 2^bits - 1].
// Uses (bits + 2) non-linear constraints vs 2*bits for dual BoundedSlack pair.
template Max2(bits) {
    signal input a;
    signal input b;
    signal output out;

    component diff = Num2Bits(bits + 1);
    diff.in <== a - b + (1 << bits);
    signal ge <== diff.out[bits];
    out <== b + ge * (a - b);
}

// 1D sliding window max of radius 1 on length 20:
//   out[c] = max(in[max(0,c-1)] .. in[min(19,c+1)])
// Uses 10 even-pair Max2 + 18 window Max2 = 28 Max2 components (vs 58 dual slacks).
template SlidingMax3Len20(bits) {
    signal input in[20];
    signal output out[20];

    component pair[10];
    for (var k = 0; k < 10; k++) {
        pair[k] = Max2(bits);
        pair[k].a <== in[2 * k];
        pair[k].b <== in[2 * k + 1];
    }

    out[0] <== pair[0].out;
    out[19] <== pair[9].out;

    component oddWin[9];
    for (var k = 0; k < 9; k++) {
        // c = 2*k + 1 covers {2k, 2k+1, 2k+2} = {pair[k], in[2k+2]}
        oddWin[k] = Max2(bits);
        oddWin[k].a <== pair[k].out;
        oddWin[k].b <== in[2 * k + 2];
        out[2 * k + 1] <== oddWin[k].out;
    }

    component evenWin[9];
    for (var k = 1; k < 10; k++) {
        // c = 2*k covers {2k-1, 2k, 2k+1} = {in[2k-1], pair[k]}
        evenWin[k - 1] = Max2(bits);
        evenWin[k - 1].a <== in[2 * k - 1];
        evenWin[k - 1].b <== pair[k].out;
        out[2 * k] <== evenWin[k - 1].out;
    }
}

// Binary-tree maximum over N elements in [0, 2^bits - 1].
template MaxArray(N, bits) {
    signal input in[N];
    signal output out;

    component cmp[N - 1];
    for (var i = 0; i < N - 1; i++) {
        cmp[i] = Max2(bits);
        cmp[i].a <== (i == 0) ? in[0] : cmp[i - 1].out;
        cmp[i].b <== in[i + 1];
    }
    out <== cmp[N - 2].out;
}

// Pack 396 Rome frontier cells (18-bit f[u], 1-bit live[u]) into 33 228-bit field words
// and hash with 2x Poseidon(16) + 1x Poseidon(4).
// Set checkRange=1 for predecessor frontier (injective unpacking), 0 when caller guarantees
// 0 <= f[u] < 2^18 and live[u] in {0,1}.
template PackFrontier396(checkRange) {
    signal input f[396];
    signal input live[396];
    signal output commit;

    component fBits[396];
    if (checkRange == 1) {
        for (var u = 0; u < 396; u++) {
            live[u] * (live[u] - 1) === 0;
            fBits[u] = Num2Bits(18);
            fBits[u].in <== f[u];
        }
    }

    signal words[33];
    for (var w = 0; w < 33; w++) {
        var acc = 0;
        for (var j = 0; j < 12; j++) {
            var u = w * 12 + j;
            acc += (f[u] * 2 + live[u]) * (1 << (19 * j));
        }
        words[w] <== acc;
    }

    component h0 = Poseidon(16);
    component h1 = Poseidon(16);
    for (var j = 0; j < 16; j++) {
        h0.inputs[j] <== words[j];
        h1.inputs[j] <== words[16 + j];
    }
    component h2 = Poseidon(4);
    h2.inputs[0] <== 205801; // DOMAIN_ROME_FRONTIER_PACK
    h2.inputs[1] <== h0.out;
    h2.inputs[2] <== h1.out;
    h2.inputs[3] <== words[32];
    commit <== h2.out;
}

// Pack 65 Taiwan frontier cells (15-bit f[u], 1-bit live[u]) into 5 240-bit field words
// and hash with 1x Poseidon(6).
template PackFrontier65(checkRange) {
    signal input f[65];
    signal input live[65];
    signal output commit;

    component fBits[65];
    if (checkRange == 1) {
        for (var u = 0; u < 65; u++) {
            live[u] * (live[u] - 1) === 0;
            fBits[u] = Num2Bits(15);
            fBits[u].in <== f[u];
        }
    }

    signal words[5];
    for (var w = 0; w < 5; w++) {
        var acc = 0;
        for (var j = 0; j < 15; j++) {
            var u = w * 15 + j;
            if (u < 65) {
                acc += (f[u] * 2 + live[u]) * (1 << (16 * j));
            }
        }
        words[w] <== acc;
    }

    component h = Poseidon(6);
    h.inputs[0] <== 206801; // DOMAIN_TAIWAN_FRONTIER_PACK
    for (var w = 0; w < 5; w++) {
        h.inputs[1 + w] <== words[w];
    }
    commit <== h.out;
}

// 2D signal matrix selection using one-hot (selX[20], selY[20]) over 20x20 grid (0 at holes).
// Costs 396 + 20 = 416 muls (no 520-constraint Vertex(396, 9) needed).
template SelectGrid2D396(cellX, cellY) {
    signal input selX[20];
    signal input selY[20];
    signal input values[396];
    signal output out;

    signal termX[396];
    signal rowSum[20];
    signal termY[20];

    var gridIdx[20][20];
    for (var r = 0; r < 20; r++) {
        for (var c = 0; c < 20; c++) {
            gridIdx[r][c] = -1;
        }
    }
    for (var u = 0; u < 396; u++) {
        gridIdx[cellY[u]][cellX[u]] = u;
        termX[u] <== selX[cellX[u]] * values[u];
    }

    var grand = 0;
    for (var r = 0; r < 20; r++) {
        var acc = 0;
        for (var c = 0; c < 20; c++) {
            if (gridIdx[r][c] >= 0) {
                acc += termX[gridIdx[r][c]];
            }
        }
        rowSum[r] <== acc;
        termY[r] <== selY[r] * rowSum[r];
        grand += termY[r];
    }
    out <== grand;
}

// B1: Rome 1-Layer Forward-Frontier Tropical Automaton Tier-2 (Update rel=1, Close rel=2).
// Advances exactly 1 slot k = oldCount -> oldCount + 1 in O(1) circuit depth (~49k R1CS under --O2),
// independent of trip length n, with exact integer equivalence to 8-layer backward Bellman DP.
template RomeForwardFrontierB1(slots, cellX, cellY, sink, rateExact, rateUpper, rateExactGrid,
                               shortCap, longCap, tag, rel, suffixMax) {
    // Public inputs (12): identical wire order to causal_update / causal_close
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

    // Private inputs: OBU key, signature, predecessor state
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

    assert(rel == 1 || rel == 2);
    component qRel = QuadEqual();
    qRel.a <== relTag;
    qRel.b <== rel;
    component qProf = QuadEqual();
    qProf.a <== profile;
    qProf.b <== tag;
    component qChg = QuadEqual();
    if (rel == 1) {
        qChg.a <== charge;
        qChg.b <== 0;
    } else {
        qChg.a <== charge;
        qChg.b <== upper;
        refundDelta === deposit - oldRefund - charge;
    }

    // B3 AGMAnchor(12) for --O2 QAP full-rank & 0-intersection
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
    revRange.in <== revision + (2 - rel);
    component infra = Num2Bits(slots + (rel == 2));
    infra.in <== infraredMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    // Decode slot index k = oldCount in [0..slots-1]
    component stepSel = Vertex(slots, 3);
    stepSel.index <== oldCount;
    if (rel == 2) {
        oldCount === slots - 1;
    }

    component infraPick = SelectSignal(slots);
    component priorBitPick = SelectSignal(slots);
    var slotBitPos = 0;
    var oldOpenCount = 0;
    for (var i = 0; i < slots; i++) {
        infraPick.select[i] <== stepSel.select[i];
        infraPick.values[i] <== infra.out[i];
        priorBitPick.select[i] <== stepSel.select[i];
        priorBitPick.values[i] <== priorBits.out[i];
        slotBitPos += stepSel.select[i] * (1 << i);
        oldOpenCount += priorBits.out[i];
    }
    priorBitPick.out === 0; // slot k not previously opened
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
    recCommit.inputs[1] <== 1; // past == 1 for advancing slot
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

    // Verify predecessor state & frontier commitment (range-checking fOld & liveOld)
    component oldPack = PackFrontier396(1);
    for (var u = 0; u < 396; u++) {
        oldPack.f[u] <== fOld[u];
        oldPack.live[u] <== liveOld[u];
    }

    component prior = Poseidon(10);
    prior.inputs[0] <== 205103; // DOMAIN_ROME_STATE_B1_FRONTIER
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;
    prior.inputs[8] <== oldCheckpoint;
    prior.inputs[9] <== oldPack.commit;
    prior.out === prevState;

    // ---- 1-Layer Forward-Frontier Tropical Convolution (f_k -> f_{k+1}) ----
    var OFFSET = 524288; // 2^19: dead=0, live(v) = 2^19 + v in [2^19, 2^20 - 1]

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
    // If opened == 1, liveOld[curU] MUST be 1 (so selOldU.out >= OFFSET)
    component openLiveCheck = BoundedSlack(18);
    openLiveCheck.enable <== opened;
    openLiveCheck.left <== selOldU.out;
    openLiveCheck.right <== OFFSET;
    signal fOldAtU <== selOldU.out - OFFSET;

    // Select rateExact[oldCount][curU] using 8x Lookup2D20 (168 muls)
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

    // Place non-sink cells into 20x20 grid (holes & sinks are 0)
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

    // 7x7 = 49 cover centers {1,4,7,10,13,16,18}^2 cover every cell of the 20x20 grid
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

        // Linearly select suffixMax[oldCount + 1][v] (0 constraints!)
        var nxtSuf = 0;
        for (var i = 0; i < slots; i++) {
            nxtSuf += stepSel.select[i] * suffixMax[i + 1][v];
        }
        termBound[v] <== fNew[v] + nxtSuf;

        // Dual bound: upper >= fNew[v] + suffixMax[k+1][v] whenever liveNew[v] == 1.
        // Also rules out faking liveNew[v]=1 when encNew[v]=0 (since upper + 2^19 - nxtSuf >= 377088 >= 2^18)
        // and enforces 0 <= fNew[v] <= upper < 2^18 for injective packing!
        termSlack[v] = BoundedSlack(18);
        termSlack[v].enable <== liveNew[v];
        termSlack[v].left <== upper;
        termSlack[v].right <== termBound[v];
    }

    // Primal attainment witness: argMaxV proves upper == max_{liveNew[v]==1} (fNew[v] + nextSuffix[v])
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

    // Next state or terminal commitment
    if (rel == 1) {
        component newPack = PackFrontier396(0);
        for (var v = 0; v < 396; v++) {
            newPack.f[v] <== fNew[v];
            newPack.live[v] <== liveNew[v];
        }
        component next = Poseidon(10);
        next.inputs[0] <== 205103;
        next.inputs[1] <== identity.out;
        next.inputs[2] <== revision + 1;
        next.inputs[3] <== newMask;
        next.inputs[4] <== oldCount + 1;
        next.inputs[5] <== upper;
        next.inputs[6] <== oldRefund + refundDelta;
        next.inputs[7] <== newSalt;
        next.inputs[8] <== newChk.out;
        next.inputs[9] <== newPack.commit;
        next.out === nextState;
    } else {
        component terminal = Poseidon(6);
        terminal.inputs[0] <== 205401;
        terminal.inputs[1] <== identity.out;
        terminal.inputs[2] <== revision + 1;
        terminal.inputs[3] <== newMask;
        terminal.inputs[4] <== newChk.out;
        terminal.inputs[5] <== newSalt;
        terminal.out === nextState;
        infra.out[slots] * (slots - (oldOpenCount + opened)) === 0;
    }

    // Escrow conservation guards (refundDelta >= 0 enables advancing zero-drop / unwaived-gap slots & M4 cover frames)
    component amounts[7];
    amounts[0] = Num2Bits(32); amounts[0].in <== deposit;
    amounts[1] = Num2Bits(32); amounts[1].in <== oldRefund;
    amounts[2] = Num2Bits(32); amounts[2].in <== oldUpper;
    amounts[3] = Num2Bits(18); amounts[3].in <== upper;
    amounts[4] = Num2Bits(32); amounts[4].in <== oldUpper - upper;
    amounts[5] = Num2Bits(32); amounts[5].in <== refundDelta;
    amounts[6] = Num2Bits(32); amounts[6].in <== deposit - upper - oldRefund - refundDelta;
}

// B1: Taiwan M06A 1-Layer Forward-Frontier Tropical Automaton Tier-2 (Update rel=1, Close rel=2).
template TaiwanForwardFrontierB1(n, bits, slots, E, edges, outOffsets, inEdges, inOffsets, nInMaxOps,
                                 feeSmall, feeLarge, feeTrailer, profileTag, rel, suffixMax) {
    // Public inputs (13): identical wire order to m06a_update / m06a_close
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

    assert(rel == 1 || rel == 2);
    component qRel = QuadEqual();
    qRel.a <== relTag;
    qRel.b <== rel;
    component qProf = QuadEqual();
    qProf.a <== profile;
    qProf.b <== profileTag;
    component qChg = QuadEqual();
    if (rel == 1) {
        qChg.a <== charge;
        qChg.b <== 0;
    } else {
        qChg.a <== charge;
        qChg.b <== upper;
        refundDelta === deposit - oldRefund - charge;
    }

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

    // Identity & PK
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
    revRange.in <== revision + (2 - rel);
    component infra = Num2Bits(slots + (rel == 2));
    infra.in <== infraMask;
    component priorBits = Num2Bits(slots);
    priorBits.in <== oldMask;

    component stepSel = Vertex(slots, 3);
    stepSel.index <== oldCount;
    if (rel == 2) {
        oldCount === slots - 1;
    }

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

    component prior = Poseidon(10);
    prior.inputs[0] <== 206103; // DOMAIN_TAIWAN_STATE_B1_FRONTIER
    prior.inputs[1] <== identity.out;
    prior.inputs[2] <== revision;
    prior.inputs[3] <== oldMask;
    prior.inputs[4] <== oldCount;
    prior.inputs[5] <== oldUpper;
    prior.inputs[6] <== oldRefund;
    prior.inputs[7] <== oldSalt;
    prior.inputs[8] <== oldCheckpoint;
    prior.inputs[9] <== oldPack.commit;
    prior.out === prevState;

    // ---- 1-Layer Forward-Frontier Tropical Convolution (n=65, E=135) ----
    var OFFSET = 65536; // 2^16: dead=0, live(v) = 2^16 + v in [2^16, 2^17 - 1]

    component vU = Vertex(n, bits);
    vU.index <== curU;
    component vV = Vertex(n, bits);
    vV.index <== curV;

    // Verify (curU, curV) is a legal directed edge when opened == 1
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

    // Branch A (opened == 1)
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

    // Branch B (opened == 0): incoming-edge Max2(17) per target vertex v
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

    // Combine branches & select class-specific nextSuffix[v]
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

    // Primal attainment witness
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

    if (rel == 1) {
        component newPack = PackFrontier65(0);
        for (var v = 0; v < n; v++) {
            newPack.f[v] <== fNew[v];
            newPack.live[v] <== liveNew[v];
        }
        component next = Poseidon(10);
        next.inputs[0] <== 206103;
        next.inputs[1] <== identity.out;
        next.inputs[2] <== revision + 1;
        next.inputs[3] <== newMask;
        next.inputs[4] <== oldCount + 1;
        next.inputs[5] <== upper;
        next.inputs[6] <== oldRefund + refundDelta;
        next.inputs[7] <== newSalt;
        next.inputs[8] <== newChk.out;
        next.inputs[9] <== newPack.commit;
        next.out === nextState;
    } else {
        component terminal = Poseidon(6);
        terminal.inputs[0] <== 206401;
        terminal.inputs[1] <== identity.out;
        terminal.inputs[2] <== revision + 1;
        terminal.inputs[3] <== newMask;
        terminal.inputs[4] <== newChk.out;
        terminal.inputs[5] <== newSalt;
        terminal.out === nextState;
        infra.out[slots] * ((1 << slots) - 1 - newMask) === 0;
    }

    component amt[7];
    amt[0] = Num2Bits(32); amt[0].in <== deposit;
    amt[1] = Num2Bits(32); amt[1].in <== oldRefund;
    amt[2] = Num2Bits(32); amt[2].in <== oldUpper;
    amt[3] = Num2Bits(15); amt[3].in <== upper;
    amt[4] = Num2Bits(32); amt[4].in <== oldUpper - upper;
    amt[5] = Num2Bits(32); amt[5].in <== refundDelta;
    amt[6] = Num2Bits(32); amt[6].in <== deposit - upper - oldRefund - refundDelta;
}
