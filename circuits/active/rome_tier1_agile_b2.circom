pragma circom 2.1.9;
include "rome_tier1_templates.circom";

component main {public [relTag, sid, revision, profile, entry, pkCommit, deposit, infraredMask, prevState, nextState, refundDelta, charge]} = RomeTier1AgileB2(
    8,
    128,
    400,
    9805325067779245443095066234754208243999672700079385402385361003127236372706
);
