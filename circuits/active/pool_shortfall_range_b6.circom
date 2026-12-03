pragma circom 2.1.9;
include "pedersen_b6.circom";

component main {public [cPoolX, cPoolY, sigma]} = PoolShortfallRangeB6(48);
