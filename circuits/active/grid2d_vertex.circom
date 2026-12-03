pragma circom 2.1.9;

include "potential.circom";

// 2D factored decoder for Rome's 396-cell 20x20 grid (holes at (13,1), (14,1), (1,5), (10,16);
// sinks at cell 32=(12,1) and cell 245=(8,12)).
// Replaces 520-constraint Vertex(396, 9) with two Vertex(20, 5) decoders + 8 quadratic guards.
template Grid2DVertexRome() {
    signal input index;
    signal output x;
    signal output y;
    signal output selX[20];
    signal output selY[20];
    signal output isSink;

    // Witness computation: map cell index in [0..395] to 20x20 flat grid position in [0..399]
    var flat = index;
    if (index >= 33) {
        flat += 2;
    }
    if (index >= 99) {
        flat += 1;
    }
    if (index >= 327) {
        flat += 1;
    }
    y <-- flat \ 20;
    x <-- flat % 20;

    component vx = Vertex(20, 5);
    vx.index <== x;
    component vy = Vertex(20, 5);
    vy.index <== y;

    for (var c = 0; c < 20; c++) {
        selX[c] <== vx.select[c];
        selY[c] <== vy.select[c];
    }

    // Exclude the 4 empty grid holes: (13,1), (14,1), (1,5), (10,16)
    selY[1] * (selX[13] + selX[14]) === 0;
    selY[5] * selX[1] === 0;
    selY[16] * selX[10] === 0;

    // Exact row-major cell ID offset across the 4 holes
    var yGe2 = 0;
    for (var r = 2; r < 20; r++) {
        yGe2 += selY[r];
    }
    var xGe15 = 0;
    for (var c = 15; c < 20; c++) {
        xGe15 += selX[c];
    }
    signal row1AfterHoles <== selY[1] * xGe15;
    var afterHoles12 = yGe2 + row1AfterHoles;

    var yGe6 = 0;
    for (var r = 6; r < 20; r++) {
        yGe6 += selY[r];
    }
    var xGe2 = 0;
    for (var c = 2; c < 20; c++) {
        xGe2 += selX[c];
    }
    signal row5AfterHole <== selY[5] * xGe2;
    var afterHole3 = yGe6 + row5AfterHole;

    var yGe17 = 0;
    for (var r = 17; r < 20; r++) {
        yGe17 += selY[r];
    }
    var xGe11 = 0;
    for (var c = 11; c < 20; c++) {
        xGe11 += selX[c];
    }
    signal row16AfterHole <== selY[16] * xGe11;
    var afterHole4 = yGe17 + row16AfterHole;

    index === 20 * y + x - 2 * afterHoles12 - afterHole3 - afterHole4;

    // Exact sink indicator: cell 32 = (12, 1), cell 245 = (8, 12)
    signal sink0 <== selY[1] * selX[12];
    signal sink1 <== selY[12] * selX[8];
    isSink <== sink0 + sink1;
}

// 2D lookup of a compile-time 20x20 table using (selX, selY) in exactly 20 constraints.
template Lookup2D20(table) {
    signal input selX[20];
    signal input selY[20];
    signal output out;
    signal rowTerm[20];
    var total = 0;
    for (var r = 0; r < 20; r++) {
        var rowVal = 0;
        for (var c = 0; c < 20; c++) {
            rowVal += selX[c] * table[r][c];
        }
        rowTerm[r] <== selY[r] * rowVal;
        total += rowTerm[r];
    }
    out <== total;
}
