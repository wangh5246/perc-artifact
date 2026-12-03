pragma circom 2.1.9;
include "merkle16_b2.circom";

component main {public [cls, slot, vertex, bucket, expected, tableRoot]} = TaiwanStatefulMileageB2();
