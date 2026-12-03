# PERC Paper Artifacts

This repository contains the reproducible artifacts for the paper
**Private Escrow Release and Clearing for Pre-Authorized Road-Charge Holds (PERC)**.

## Repository Structure

- `circuits/`: All **20** level-2-optimized (`--O2`) anchored Circom relations
  (12 per-session/agile/mileage/shortfall relations plus 8 unified
  `Poseidon(11)` Pool-Aggregate relations spanning Tier-1 Update, Tier-2
  Update, single-proof Pool Fast-Close, and authenticated `[L_*, U^*]` Pool
  Dispute-Close on Rome and Taiwan), shared templates, and vendored MIT
  `circomlib`.
- `verification_keys/`: All **20** independent randomized-gamma BN254 Groth16
  verification keys, the PLONK Tier-1 verification key, and the 20-relation
  lineage distinctness manifest.
- `proof_samples/`: Live-verifiable real cryptographic proofs across all 20
  relations, including **8** live 64 MiB Raspberry Pi 4 unified Pool proofs,
  **14** unique same-vehicle fault-to-clearing replay proofs, frozen relation
  and Rome two-subtree Merkle boundary proofs, and the PLONK Tier-1 proof.
- `obu_streaming/`: Zero-full-mmap 64 MiB chunked streaming prover C++ source
  (`streaming_prover.cpp`) and ARM64 Same-Task Isolated TCB daemon source
  (`same_task_tcb_daemon.cpp`).
- `rust_ledger/`: Full source of the Rust `ark-bn254` full-durability SQLite
  WAL CAS ledger (`perc_pool_ledger`), excluding compiled binaries and database
  files.
- `formal_tla/`: TLA+ ledger specifications and standalone zero-dependency
  Python explicit-state BFS verifiers matching TLC2 bit-for-bit:
  1. `PoolDisputeLifecycle.tla` (`947,921` distinct states, `2,958,424`
     generated states, depth `22`, `0` violations, `6/6` mutants caught).
  2. `PercEscrowLedger.tla` (`234,594` distinct states, `2/2` mutants caught).
- `experiments/`: Aggregate evaluation receipts covering live 20-circuit M4 and
  64 MiB Raspberry Pi 4 benchmarks, Algorithm 1 live Pi 4 runs, synchronous WAL
  arrival-to-cash latencies, Rust same-vehicle replay and witness custody,
  Theorem 3(c) hard-solvency LPs, Direction A critical-band and equal-capital
  evaluation, Direction B three-way occlusion multiplicity, and unified-clock
  162-row commercial sub-fleet and corridor-pool scaling.
- `scripts/`: Live binary R1CS QAP and 20-VK auditor, live `snarkjs` proof
  verifier, and live Theorem 3(c) exact-Fraction/LP and Direction A/B/sub-fleet
  privacy verifier.

## Verification Entry Point (macOS Bash 3.2 and Linux Bash)

Run all six artifact verification gates in one command:

```bash
/bin/bash verify_all.sh
```

### Prerequisites

- Python 3.9+ with `numpy` and `scipy`
- `circom` (for live `--O2` binary R1CS QAP rank verification)
- `snarkjs` (for live Groth16 / PLONK proof verification)
- Optional: `cargo` / Rust toolchain (for offline unit tests of `rust_ledger`)

## Data Notice

Raw mobility trajectories, row-level tiebacks, private witnesses, and
operational ledger databases are excluded in accordance with upstream dataset
terms. Rome taxi traces derive from the CRAWDAD `roma/taxi` dataset and Taiwan
freeway gantry data derive from the Taiwan Freeway Bureau TDCS M06A open
dataset.
