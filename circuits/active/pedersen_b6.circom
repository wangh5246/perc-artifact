pragma circom 2.1.9;

include "bitify.circom";
include "babyjub.circom";
include "escalarmulfix.circom";
include "agm_anchor.circom";

// BabyJubJub twisted-Edwards Pedersen commitment:
//   C = value * G + blinding * H
// where G = BASE8 and H = 8 * HashToBabyJub("PERC_COMBO_B_PEDERSEN_H|0")
// are independent prime-order-subgroup generators (unknown dlog_G(H)).
// Allows value == 0 cleanly (constant-rate cover frames!) because EscalarMulFix
// outputs identity (0, 1) on zero scalar and BabyAdd is complete on BabyJubJub.
template PedersenCommitB6(valBits) {
    signal input value;
    signal input blinding;
    signal output cx;
    signal output cy;

    var G[2] = [
        5299619240641551281634865583518297030282874472190772894086521144482721001553,
        16950150798460657717958625567821834550301663161624707787222815936182638968203
    ];
    var H[2] = [
        19315996091647167247237929709850676182921959191448654900703916858328317570395,
        13706822281691260820320308261771569155142799349315850066800068520848335054646
    ];

    component vBits = Num2Bits(valBits);
    vBits.in <== value;
    component bBits = Num2Bits(251);
    bBits.in <== blinding;

    component mulG = EscalarMulFix(valBits, G);
    for (var i = 0; i < valBits; i++) {
        mulG.e[i] <== vBits.out[i];
    }
    component mulH = EscalarMulFix(251, H);
    for (var i = 0; i < 251; i++) {
        mulH.e[i] <== bBits.out[i];
    }
    component sumPt = BabyAdd();
    sumPt.x1 <== mulG.out[0];
    sumPt.y1 <== mulG.out[1];
    sumPt.x2 <== mulH.out[0];
    sumPt.y2 <== mulH.out[1];

    cx <== sumPt.xout;
    cy <== sumPt.yout;
}

// Compact ~1,100-constraint aggregate pool shortfall range proof:
// Proves sum R_i >= sigma against public aggregate BabyJubJub commitment
// C_pool = sum C_{R,i} = rSum * G + blindingSum * H and public threshold sigma.
template PoolShortfallRangeB6(valBits) {
    signal input cPoolX;
    signal input cPoolY;
    signal input sigma;

    signal input rSum;
    signal input blindingSum;

    component sigmaRange = Num2Bits(valBits);
    sigmaRange.in <== sigma;

    component surplusRange = Num2Bits(valBits);
    surplusRange.in <== rSum - sigma;

    component ped = PedersenCommitB6(valBits);
    ped.value <== rSum;
    ped.blinding <== blindingSum;
    ped.cx === cPoolX;
    ped.cy === cPoolY;

    component anc = AGMAnchor(3);
    anc.pub[0] <== cPoolX;
    anc.pub[1] <== cPoolY;
    anc.pub[2] <== sigma;
}
