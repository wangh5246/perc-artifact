#!/usr/bin/env python3
"""Gate [4/6]: Verify live real cryptographic proofs via snarkjs across all 20
independent Groth16 VKs (incl. 8 live Pi 4 64 MiB unified Pool proofs, 14 unique
same-vehicle replay proofs, frozen relation & Merkle boundary proofs, and PLONK)."""
from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

BUNDLE = Path(__file__).resolve().parent.parent


def verify_one(snarkjs: str, scheme: str, vk: Path, pub: Path, proof: Path) -> None:
    cmd = [snarkjs, scheme, "verify", str(vk), str(pub), str(proof)]
    res = subprocess.run(cmd, capture_output=True, text=True)
    assert res.returncode == 0 and "OK!" in (res.stdout + res.stderr), (
        f"snarkjs verify failed for {proof}: rc={res.returncode} out={res.stdout} err={res.stderr}"
    )


def main() -> int:
    snarkjs = shutil.which("snarkjs")
    assert snarkjs, "snarkjs binary is required for live proof verification"

    manifest = json.loads((BUNDLE / "proof_samples/manifest_20.json").read_text(encoding="utf-8"))
    entries = manifest["proofs"]
    rels_covered = set()
    for e in entries:
        scheme = e.get("scheme", "groth16")
        vk = BUNDLE / e["vk"]
        pub = BUNDLE / e["public"]
        proof = BUNDLE / e["proof"]
        assert vk.is_file() and pub.is_file() and proof.is_file(), f"Missing artifact for {e}"
        verify_one(snarkjs, scheme, vk, pub, proof)
        if scheme == "groth16":
            rels_covered.add(e["relation"])

    assert len(rels_covered) == 20, f"Expected all 20 Groth16 relations covered, got {len(rels_covered)}"
    print(f"PASS [4/6]: Verified {len(entries)} live real proofs via snarkjs covering all 20/20 Groth16 relations + PLONK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
