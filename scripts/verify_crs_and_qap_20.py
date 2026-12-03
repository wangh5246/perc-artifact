#!/usr/bin/env python3
"""Gate [3/6]: Audit all 20 independent randomized-gamma_r BN254 VKs (subgroup +
pairwise distinctness) and live Circom --O2 binary R1CS raw + padded QAP
full-rank and zero public/private span intersection across all 20 relations."""
from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUNDLE = HERE.parent
sys.path.insert(0, str(HERE))

from r1cs_header import read_header
from verify_qap_and_vkeys import P, Q, U32, insert, r1cs_rank, sections, verify_vkey

G2_GEN = (
    (10857046999023057135944570762232829481370756359578518086990519993285655852781,
     11559732032986387107991004021392285783925812861821192530917403151452391805634),
    (8495653923123431417604973247489272438418190587263600148770280649306958101930,
     4082367875863433681332203403145435568316851327593401208105741076214120093531),
)


def fq2_add(a, b):
    return ((a[0] + b[0]) % Q, (a[1] + b[1]) % Q)


def fq2_sub(a, b):
    return ((a[0] - b[0]) % Q, (a[1] - b[1]) % Q)


def fq2_mul(a, b):
    return ((a[0] * b[0] - a[1] * b[1]) % Q, (a[0] * b[1] + a[1] * b[0]) % Q)


def fq2_inv(a):
    den = (a[0] * a[0] + a[1] * a[1]) % Q
    inv_den = pow(den, -1, Q)
    return ((a[0] * inv_den) % Q, (-a[1] * inv_den) % Q)


B_TWIST = fq2_mul((3, 0), fq2_inv((9, 1)))


def g2_on_curve(pt) -> bool:
    x, y = pt
    return fq2_mul(y, y) == fq2_add(fq2_mul(fq2_mul(x, x), x), B_TWIST)


def g2_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if fq2_add(y1, y2) == (0, 0):
            return None
        num = fq2_mul((3, 0), fq2_mul(x1, x1))
        den = fq2_add(y1, y1)
    else:
        num = fq2_sub(y2, y1)
        den = fq2_sub(x2, x1)
    lam = fq2_mul(num, fq2_inv(den))
    x3 = fq2_sub(fq2_sub(fq2_mul(lam, lam), x1), x2)
    y3 = fq2_sub(fq2_mul(lam, fq2_sub(x1, x3)), y1)
    return (x3, y3)


def g2_mul(pt, scalar: int):
    acc = None
    cur = pt
    n = scalar
    while n > 0:
        if n & 1:
            acc = g2_add(acc, cur)
        cur = g2_add(cur, cur)
        n >>= 1
    return acc


def parse_g1(raw):
    x, y, z = int(raw[0]), int(raw[1]), int(raw[2])
    assert z == 1 and 0 <= x < Q and 0 <= y < Q
    return (x, y)


def parse_g2(raw):
    x = (int(raw[0][0]), int(raw[0][1]))
    y = (int(raw[1][0]), int(raw[1][1]))
    z = (int(raw[2][0]), int(raw[2][1]))
    assert z == (1, 0), f"Non-affine G2 point {z}"
    for c in (*x, *y):
        assert 0 <= c < Q
    return (x, y)


def raw_pure_public_rank(r1cs_path: Path) -> dict:
    hdr = read_header(r1cs_path)
    n_pub = hdr["public_inputs"] + hdr["public_outputs"]
    k = n_pub + 1
    with r1cs_path.open("rb") as f:
        off, length = sections(f, b"r1cs", {1}, r1cs_path.stat().st_size)[2]
        f.seek(off)
        data = memoryview(f.read(length))
    pure_basis = {}
    pos = 0
    for _ in range(hdr["constraints"]):
        for m in range(3):
            terms, = U32.unpack_from(data, pos)
            pos += 4
            end = pos + terms * 36
            if m == 0:
                pub_entries = {}
                has_priv = False
                while pos < end:
                    wire, = U32.unpack_from(data, pos)
                    coeff = int.from_bytes(data[pos + 4 : pos + 36], "little")
                    pos += 36
                    if coeff == 0:
                        continue
                    if wire < k:
                        pub_entries[wire] = (pub_entries.get(wire, 0) + coeff) % P
                    else:
                        has_priv = True
                if pub_entries and not has_priv:
                    insert(pure_basis, [pub_entries.get(i, 0) for i in range(k)])
            else:
                pos = end
    assert pos == length
    return {
        "raw_pure_public_a_rank": len(pure_basis),
        "raw_zero_intersection_proven": len(pure_basis) == k,
    }


ACTIVE_20_SPECS = [
    ("rome_tier1_update_b3", "circuits/active/rome_tier1_update_b3.circom", 15124, 12),
    ("taiwan_tier1_update_b3", "circuits/active/taiwan_tier1_update_b3.circom", 14530, 13),
    ("rome_tier1_fast_close_b1", "circuits/active/rome_tier1_fast_close_b1.circom", 14818, 12),
    ("taiwan_tier1_fast_close_b1", "circuits/active/taiwan_tier1_fast_close_b1.circom", 14308, 13),
    ("rome_tier2_frontier_update_b1", "circuits/active/rome_tier2_frontier_update_b1.circom", 55960, 12),
    ("rome_tier2_frontier_close_b1", "circuits/active/rome_tier2_frontier_close_b1.circom", 54336, 12),
    ("taiwan_tier2_frontier_update_b1", "circuits/active/taiwan_tier2_frontier_update_b1.circom", 12256, 13),
    ("taiwan_tier2_frontier_close_b1", "circuits/active/taiwan_tier2_frontier_close_b1.circom", 11793, 13),
    ("rome_tier1_agile_b2", "circuits/active/rome_tier1_agile_b2.circom", 27552, 12),
    ("taiwan_tier1_agile_b2", "circuits/active/taiwan_tier1_agile_b2.circom", 26587, 13),
    ("taiwan_stateful_mileage_b2", "circuits/active/taiwan_stateful_mileage_b2.circom", 3157, 6),
    ("pool_shortfall_range_b6", "circuits/active/pool_shortfall_range_b6.circom", 1024, 3),
    ("rome_pool_tier1_update_unified", "circuits/active/rome_pool_tier1_update_unified.circom", 26355, 13),
    ("taiwan_pool_tier1_update_unified", "circuits/active/taiwan_pool_tier1_update_unified.circom", 19457, 14),
    ("rome_pool_tier2_update_unified", "circuits/active/rome_pool_tier2_update_unified.circom", 104939, 13),
    ("taiwan_pool_tier2_update_unified", "circuits/active/taiwan_pool_tier2_update_unified.circom", 18390, 14),
    ("rome_pool_fast_close_unified", "circuits/active/rome_pool_fast_close_unified.circom", 19366, 13),
    ("taiwan_pool_fast_close_unified", "circuits/active/taiwan_pool_fast_close_unified.circom", 15966, 14),
    ("rome_pool_dispute_close_lu_unified", "circuits/active/rome_pool_dispute_close_lu_unified.circom", 99737, 13),
    ("taiwan_pool_dispute_close_lu_unified", "circuits/active/taiwan_pool_dispute_close_lu_unified.circom", 15765, 14),
]


def main() -> int:
    alphas, betas, gammas, deltas = set(), set(), set(), set()

    for rel, _, _, n_pub in ACTIVE_20_SPECS:
        vk_path = BUNDLE / "verification_keys" / rel / "verification_key.json"
        assert vk_path.is_file(), f"Missing {vk_path}"
        verify_vkey(vk_path, n_pub)
        vk = json.loads(vk_path.read_text(encoding="utf-8"))
        a_pt = parse_g1(vk["vk_alpha_1"])
        b_pt = parse_g2(vk["vk_beta_2"])
        g_pt = parse_g2(vk["vk_gamma_2"])
        d_pt = parse_g2(vk["vk_delta_2"])
        for label, pt in (("vk_beta_2", b_pt), ("vk_gamma_2", g_pt), ("vk_delta_2", d_pt)):
            assert g2_on_curve(pt), f"{rel} {label} not on BN254 G2 twist"
            assert g2_mul(pt, P) is None, f"{rel} {label} failed BN254 prime-order subgroup check"
        assert g_pt != G2_GEN, f"{rel} has trivial gamma == [1]_2"
        alphas.add(a_pt)
        betas.add(b_pt)
        gammas.add(g_pt)
        deltas.add(d_pt)

    assert len(alphas) == 20 and len(betas) == 20 and len(gammas) == 20 and len(deltas) == 20, (
        f"Expected 20 distinct (alpha, beta, gamma, delta), got {(len(alphas), len(betas), len(gammas), len(deltas))}"
    )

    circom_bin = shutil.which("circom")
    assert circom_bin, "circom binary is required for live --O2 QAP audit"
    with tempfile.TemporaryDirectory(prefix="perc_qap20_") as td:
        tmp = Path(td)
        for rel, src_rel, exp_o2, exp_pub in ACTIVE_20_SPECS:
            src = BUNDLE / src_rel
            assert src.is_file(), f"Missing {src}"
            out_dir = tmp / rel
            out_dir.mkdir(parents=True, exist_ok=True)
            cmd = [
                circom_bin,
                str(src),
                "--r1cs",
                "--O2",
                "-l", str(BUNDLE / "circuits/active"),
                "-l", str(BUNDLE / "circuits/common"),
                "-l", str(BUNDLE / "circuits/vendor/circomlib/circuits"),
                "-o", str(out_dir),
            ]
            res = subprocess.run(cmd, capture_output=True, text=True)
            assert res.returncode == 0, f"circom failed for {rel}: {res.stderr}"
            r1cs_path = out_dir / f"{src.stem}.r1cs"
            hdr = read_header(r1cs_path)
            assert hdr["constraints"] == exp_o2, f"{rel}: O2={hdr['constraints']} != {exp_o2}"
            assert hdr["public_inputs"] + hdr["public_outputs"] == exp_pub, f"{rel}: n_pub mismatch"
            rk = r1cs_rank(r1cs_path)
            assert rk["raw_r1cs_a_public_rank"] == exp_pub + 1, f"{rel}: raw rank fail {rk}"
            assert rk["qap_a_public_rank"] == exp_pub + 1, f"{rel}: padded rank fail {rk}"
            assert rk["qap_public_private_span_intersection_dimension"] == 0, f"{rel}: padded zero-intersection fail {rk}"
            raw_rk = raw_pure_public_rank(r1cs_path)
            assert raw_rk["raw_zero_intersection_proven"], f"{rel}: raw zero-intersection fail {raw_rk}"

    print("PASS [3/6]: All 20 independent VKs (subgroup + 20/20 distinct alpha/beta/gamma/delta) and live --O2 QAP full-rank & 0-intersection verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
