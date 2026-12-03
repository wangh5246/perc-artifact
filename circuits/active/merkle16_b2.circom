pragma circom 2.1.9;

include "poseidon.circom";
include "bitify.circom";
include "potential.circom";
include "agm_anchor.circom";

// 16-way Poseidon Merkle step: checks that `elem` matches `group[pos]` and returns Poseidon(16)(group).
template Poseidon16Step() {
    signal input elem;
    signal input pos;       // in [0..15]
    signal input group[16];
    signal output parent;

    component sel = Vertex(16, 4);
    sel.index <== pos;
    component pick = SelectSignal(16);
    for (var j = 0; j < 16; j++) {
        pick.select[j] <== sel.select[j];
        pick.values[j] <== group[j];
    }
    pick.out === elem;

    component h = Poseidon(16);
    for (var j = 0; j < 16; j++) {
        h.inputs[j] <== group[j];
    }
    parent <== h.out;
}

// Depth-2 Poseidon(16) Merkle proof for Rome's 396-leaf vertex-tariff tree:
//   leaf index u = 256*b2 + 16*b1 + b0 (b0 in 0..15, b1 in 0..15, b2 in 0..1)
//   Level 0: 25 leaf groups of 16 -> L0[0..24]
//   Level 1: 2 mid groups of 16 (L0[0..15] -> midRoot[0], L0[16..24]+7 zeros -> midRoot[1])
//   Root: Poseidon(6)(509601, 1, 396, 8, midRoot[0], midRoot[1]) (checked ONCE per proof!)
template RomeVertexTariffProofB2() {
    signal input vertexIdx;        // in [0..395]
    signal input word;             // 210-bit packed BN254 scalar
    signal input leafGroup[16];
    signal input midGroup[16];
    signal input midRoot[2];

    // Unpack 8 slot rates (6 bits each) + 9 suffix maxima (18 bits each) = 210 bits
    signal output rates[8];
    signal output suffixes[9];

    component idxBits = Num2Bits(9);
    idxBits.in <== vertexIdx;
    var b0 = idxBits.out[0] + 2*idxBits.out[1] + 4*idxBits.out[2] + 8*idxBits.out[3];
    var b1 = idxBits.out[4] + 2*idxBits.out[5] + 4*idxBits.out[6] + 8*idxBits.out[7];
    signal b2 <== idxBits.out[8];

    component step0 = Poseidon16Step();
    step0.elem <== word;
    step0.pos <== b0;
    for (var j = 0; j < 16; j++) {
        step0.group[j] <== leafGroup[j];
    }

    component step1 = Poseidon16Step();
    step1.elem <== step0.parent;
    step1.pos <== b1;
    for (var j = 0; j < 16; j++) {
        step1.group[j] <== midGroup[j];
    }

    signal expectedMid <== midRoot[0] + b2 * (midRoot[1] - midRoot[0]);
    step1.parent === expectedMid;

    component wBits = Num2Bits(210);
    wBits.in <== word;
    for (var i = 0; i < 8; i++) {
        var r = 0;
        for (var b = 0; b < 6; b++) {
            r += wBits.out[6 * i + b] * (1 << b);
        }
        rates[i] <== r;
    }
    for (var k = 0; k < 9; k++) {
        var s = 0;
        for (var b = 0; b < 18; b++) {
            s += wBits.out[48 + 18 * k + b] * (1 << b);
        }
        suffixes[k] <== s;
    }
}

// Depth-2 Poseidon(16) Merkle proof for Taiwan's 195-leaf (3 classes x 65 vertices) agile tariff tree:
//   leaf index idx = vehClass * 65 + vertexIdx in [0..194] <= 16^2 = 256
//   word = rate (12 bits) + 9 * suffix (15 bits each) = 147 bits < 253
//   Root: Poseidon(5)(509602, 2, 65, 8, treeRoot)
template TaiwanVertexTariffProofB2() {
    signal input leafIdx;          // vehClass * 65 + vertexIdx in [0..194]
    signal input word;             // 147-bit packed scalar
    signal input leafGroup[16];
    signal input midGroup[16];
    signal input treeRoot;

    signal output rate;
    signal output suffixes[9];

    component idxBits = Num2Bits(8);
    idxBits.in <== leafIdx;
    var b0 = idxBits.out[0] + 2*idxBits.out[1] + 4*idxBits.out[2] + 8*idxBits.out[3];
    var b1 = idxBits.out[4] + 2*idxBits.out[5] + 4*idxBits.out[6] + 8*idxBits.out[7];

    component step0 = Poseidon16Step();
    step0.elem <== word;
    step0.pos <== b0;
    for (var j = 0; j < 16; j++) {
        step0.group[j] <== leafGroup[j];
    }

    component step1 = Poseidon16Step();
    step1.elem <== step0.parent;
    step1.pos <== b1;
    for (var j = 0; j < 16; j++) {
        step1.group[j] <== midGroup[j];
    }
    step1.parent === treeRoot;

    component wBits = Num2Bits(147);
    wBits.in <== word;
    var r = 0;
    for (var b = 0; b < 12; b++) {
        r += wBits.out[b] * (1 << b);
    }
    rate <== r;
    for (var k = 0; k < 9; k++) {
        var s = 0;
        for (var b = 0; b < 15; b++) {
            s += wBits.out[12 + 15 * k + b] * (1 << b);
        }
        suffixes[k] <== s;
    }
}

// Depth-4 Poseidon(16) Merkle proof for Taiwan's stateful daily mileage suffix table:
//   19,695 leaves = 3 classes x 65 vertices x 101 2km-buckets <= 16^4 = 65,536
//   leafIdx = (cls * 65 + vertex) * 101 + bucket
//   Each leaf packs 9 slot bounds x 22 bits = 198 bits < 253 into 1 BN254 scalar.
//   Replaces 1.33 MB brute-force r5_m06a_stateful_suffix_gadget.circom (177,255 entries).
template TaiwanStatefulMileageB2() {
    // Public inputs (6)
    signal input cls;        // 0..2
    signal input slot;       // 0..8
    signal input vertex;     // 0..64
    signal input bucket;     // 0..100
    signal input expected;
    signal input tableRoot;  // Poseidon(5)(509603, 3, 65, 101, root16)

    // Private inputs
    signal input word;              // 198-bit packed leaf
    signal input pathGroups[4][16];
    signal input root16;

    // Range guards on indices
    component clsSel = Vertex(3, 2);
    clsSel.index <== cls;
    component slotSel = Vertex(9, 4);
    slotSel.index <== slot;
    component vertBits = Num2Bits(7);
    vertBits.in <== vertex;
    component vertCap = Num2Bits(7);
    vertCap.in <== 64 - vertex;
    component buckBits = Num2Bits(7);
    buckBits.in <== bucket;
    component buckCap = Num2Bits(7);
    buckCap.in <== 100 - bucket;

    signal leafIdx <== (cls * 65 + vertex) * 101 + bucket;
    component idxBits = Num2Bits(16);
    idxBits.in <== leafIdx;

    component steps[4];
    for (var d = 0; d < 4; d++) {
        steps[d] = Poseidon16Step();
        steps[d].elem <== (d == 0) ? word : steps[d - 1].parent;
        var nibble = idxBits.out[4*d] + 2*idxBits.out[4*d+1] + 4*idxBits.out[4*d+2] + 8*idxBits.out[4*d+3];
        steps[d].pos <== nibble;
        for (var j = 0; j < 16; j++) {
            steps[d].group[j] <== pathGroups[d][j];
        }
    }
    steps[3].parent === root16;

    component rootBind = Poseidon(5);
    rootBind.inputs[0] <== 509603;
    rootBind.inputs[1] <== 3;
    rootBind.inputs[2] <== 65;
    rootBind.inputs[3] <== 101;
    rootBind.inputs[4] <== root16;
    rootBind.out === tableRoot;

    // Unpack 9 x 22 = 198 bits and select slot
    component wBits = Num2Bits(198);
    wBits.in <== word;
    component pickSlot = SelectSignal(9);
    for (var k = 0; k < 9; k++) {
        var val = 0;
        for (var b = 0; b < 22; b++) {
            val += wBits.out[22 * k + b] * (1 << b);
        }
        pickSlot.select[k] <== slotSel.select[k];
        pickSlot.values[k] <== val;
    }
    pickSlot.out === expected;

    component anc = AGMAnchor(6);
    anc.pub[0] <== cls;
    anc.pub[1] <== slot;
    anc.pub[2] <== vertex;
    anc.pub[3] <== bucket;
    anc.pub[4] <== expected;
    anc.pub[5] <== tableRoot;
}
