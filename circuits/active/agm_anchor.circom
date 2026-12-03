pragma circom 2.1.9;

// Quadratic equality over F_p: (a - b)^2 === 0 <=> a == b.
// Prevents Circom --O2 linear Gaussian elimination from substituting a
// constant-pinned public input away from its AGMAnchor quadratic row.
template QuadEqual() {
    signal input a;
    signal input b;
    (a - b) * (a - b) === 0;
}

// Baghery et al. (FC'21, Fig. 1 / Thm. 1) AGM QAP public-wire anchor.
// Adds exactly (nPub + 1) symmetric quadratic constraints whose A-rows
// have zero entries on all private wires and span {e_0, e_1, ..., e_{nPub}},
// guaranteeing full column rank (nPub + 1) and zero public/private span
// intersection in BOTH raw R1CS and snarkjs-padded QAP under Circom --O2.
template AGMAnchor(nPub) {
    signal input pub[nPub];
    signal pubSq[nPub];
    signal constShiftSq;

    for (var j = 0; j < nPub; j++) {
        pubSq[j] <== pub[j] * pub[j];
    }
    constShiftSq <== (pub[0] + 1) * (pub[0] + 1);
}
