#!/bin/bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"

PY="${PYTHON_BIN:-python3}"
if ! "$PY" -c 'import numpy, scipy' >/dev/null 2>&1; then
  for cand in /usr/local/bin/python3 /opt/homebrew/bin/python3 /usr/bin/python3; do
    if [ -x "$cand" ] && "$cand" -c 'import numpy, scipy' >/dev/null 2>&1; then
      PY="$cand"
      break
    fi
  done
fi

echo "[1/6] Verifying SHA256SUMS across all artifact files..."
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS >/dev/null
elif command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS >/dev/null
else
  "$PY" -B -c '
import hashlib
from pathlib import Path
for ln in Path("SHA256SUMS").read_text().splitlines():
    digest, rel = ln.split("  ", 1)
    assert hashlib.sha256(Path(rel).read_bytes()).hexdigest() == digest, rel
'
fi
FILE_COUNT=$(wc -l < SHA256SUMS | tr -d ' ')
echo "PASS [1/6]: SHA256SUMS verified ($FILE_COUNT files)"

echo "[2/6] Scanning for forbidden host paths, raw CSV/SQLite/witnesses, manuscript files, and venue strings..."
HOST_PAT="wang""hao|wang""h5246|WH""Workspace|Obsi""dian|/Users/|/Volumes/|/home/cs306|toll""veil|way""bill|perc-""v5-|perc-""v6-|perc-""combo-b|perc-""route-c"
SCAN_HOST=$(grep -rniE "$HOST_PAT" \
  README.md circuits experiments formal_tla obu_streaming proof_samples rust_ledger scripts verification_keys 2>/dev/null || true)
if [ -n "$SCAN_HOST" ]; then
  echo "FAIL [2/6]: Forbidden host path or legacy identifier found:"
  printf "%s\n" "$SCAN_HOST"
  exit 1
fi
VENUE_PAT="use""nix|td""sc|ie""ee|conf""erence"
SCAN_VENUE=$(grep -rniE "$VENUE_PAT" \
  README.md circuits/active circuits/common experiments formal_tla obu_streaming proof_samples rust_ledger scripts verification_keys 2>/dev/null || true)
if [ -n "$SCAN_VENUE" ]; then
  echo "FAIL [2/6]: Venue-specific string found:"
  printf "%s\n" "$SCAN_VENUE"
  exit 1
fi
RAW_FORBID=$(find . -not -path "./.git/*" -not -path "./rust_ledger/target/*" \( -name "*.csv" -o -name "*.sqlite" -o -name "*.db" -o -name "*.wtns" -o -name "*.tex" -o -name "*.pdf" -o -name "*.bib" \) -type f)
if [ -n "$RAW_FORBID" ]; then
  echo "FAIL [2/6]: Forbidden raw data, witness, or paper file found: $RAW_FORBID"
  exit 1
fi
echo "PASS [2/6]: Zero host paths, zero venue strings, zero paper files, zero raw CSV/SQLite/witnesses"

echo "[3/6] Auditing all 20 independent randomized-gamma_r VKs + live --O2 Circom binary R1CS QAP full-rank & 0-intersection..."
"$PY" -B scripts/verify_crs_and_qap_20.py

echo "[4/6] Verifying live real cryptographic proofs via snarkjs across all 20 relations (incl. 8 Pi 4 + 14 same-vehicle replay + PLONK)..."
"$PY" -B scripts/verify_bundle_proofs_20.py

echo "[5/6] Verifying Rust ledger source & running live TLA+ explicit-state BFS (947,921-state PoolDisputeLifecycle 6/6 mutants + 234,594-state base 2/2 mutants)..."
"$PY" -B formal_tla/verify_tla_invariants_bfs.py
"$PY" -B formal_tla/verify_pool_dispute_tla_bfs.py --bfs-only
if command -v cargo >/dev/null 2>&1; then
  if [ "$(uname -s)" = "Darwin" ] && [ -d "/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk" ]; then
    (cd rust_ledger && SDKROOT="/Library/Developer/CommandLineTools/SDKs/MacOSX26.5.sdk" cargo test --offline --quiet)
  else
    (cd rust_ledger && cargo test --offline --quiet)
  fi
  echo "PASS [5/6-rust]: cargo test --offline passed (4/4 unit tests)"
else
  echo "INFO [5/6-rust]: cargo unavailable; Rust ledger source integrity verified via SHA256SUMS"
fi

echo "[6/6] Verifying Theorem 3(c) 504 exact-Fraction LPs, Direction A critical-band identities, Direction B multiplicity, live Pi 4 20-circuit, and 162-row sub-fleet receipts..."
"$PY" -B scripts/verify_privacy_and_receipts.py

echo "ARTIFACTS_ALL_PASS: true"
