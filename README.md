# ScalePSI: Maliciously Secure Authenticated Circuit-PSI with Hidden Intersection Cardinality

Reference C++20 implementation, experimental benchmark suite, executable verification harness, and Lean 4.19 mechanization for **ScalePSI: Maliciously Secure Authenticated Circuit-PSI with Hidden Intersection Cardinality**.

---

## Overview

**ScalePSI** is a dedicated two-party maliciously secure Circuit-PSI protocol that hides intersection cardinality $|X \cap Y|$ while delivering SPDZ-authenticated secret shares of matched keys $[Z_i] = [x_i f_i^*]$ and row-aligned binary match indicators $[f_i^*] = [\mathbf{1}\{x_i \in Y\}]$ in Alice's original input order, with dealer-free preprocessing from P-256 base OTs.

### Key Highlights ($n = 2^{16}$, 8 threads/party, two-container Docker TCP)
- **Online Communication**: **14.87 MB** (226.9 B/item) — **58.3% less** than McPSI (PETS'25, 35.65 MB) and **88.5% less** than the published SH-DOPRF figure (ACM CCS'26, 129.00 MB).
- **Isolated Online Latency (10-trial median, preprocessing complete)**:
  - **LAN (10 Gbps, 0.2 ms RTT)**: **1.09 s** (2.87× faster than McPSI's 3.14 s)
  - **WAN-100M (100 Mbps, 40 ms RTT)**: **3.09 s** (2.22× faster than McPSI's 6.85 s)
  - **WAN-50M (50 Mbps, 80 ms RTT)**: **5.18 s** (2.25× faster than McPSI's 11.65 s)
- **Single-Session Dealer-Free Preprocessing (Stage 3 power-chain check enabled)**: **3.81 GB** offline per session, taking **151.1 s** on LAN (full LAN join from scratch: **154.5 s**) and **608.9–1,077.4 s** on WAN-100M/WAN-50M within **2.81 GiB / 2.58 GiB** peak RSS; unified LAN scaling is **6.3×–8.6× faster** than McPSI across $n \in \{2^{10}, 2^{12}, 2^{14}\}$.
- **Formal & Executable Verification**: 83 Lean 4.19 modules (41 axiom-audited declarations relying strictly on `propext`, `Classical.choice`, and `Quot.sound`) plus exact-dimension protocol checkers covering all 83,909 logical records and 84,085 frames.

---

## Repository Layout

```text
ScalePSI/
├── impl/
│   ├── Makefile                # C++20 build (PCLMULQDQ, AES-NI, AVX2, SHA-NI, OpenMP)
│   ├── src/
│   │   ├── gf128.hpp           # GF(2^128) PCLMULQDQ, Cantor Additive FFT, BLS Transposed Evaluation
│   │   ├── crypto.hpp          # P-256 PVW Base OT, AES-NI GGM trees, SHA-256 PROM
│   │   ├── net.hpp             # Framed full-duplex TCP channel & round/byte accounting
│   │   ├── cuckoo.hpp          # Hopcroft-Karp bipartite matching & Fisher-Yates Beneš 2-coloring
│   │   ├── params.hpp          # Canonical protocol parameters (n=65,536, K=1,024, N=66,048, D=229)
│   │   ├── state.hpp           # BDOZ/SPDZ correlation state containers & FaultKind definitions
│   │   ├── offline.hpp         # Stages 1-3: Registration, 1,048 GGM Windows, Products, Power-Chain & Main Table
│   │   ├── online.hpp          # Stages 4-8: Route, 3 Degree-34 Proofs, 5-Layer Zero Test, Return & Refresh
│   │   ├── main.cpp            # CLI driver (full / online-only, fault injection, downstream SPDZ circuits)
│   │   └── ablation.cpp        # Component-level ablation microbenchmarks
│   ├── scripts/                # End-to-end test, two-container Docker benchmark, and figure plotting scripts
│   └── results/                # Raw JSON experimental logs and vector PDF figures
├── lean/                       # Lean 4.19 mechanization (83 modules, 41 axiom-audited declarations)
└── code/                       # Analytical message schedule (message_sizes.csv), error ledger & executable checkers
```

---

## 1. Building & Running the C++20 Implementation

### Prerequisites
- Linux (tested on Ubuntu 24.04) with x86-64 CPU supporting `PCLMULQDQ`, `AES-NI`, `AVX2`, and `SHA-NI`
- `g++` (GCC 13+ with C++20 and OpenMP) and `libssl-dev` (OpenSSL 3.x)

### Build & Correctness Verification
```bash
cd impl
make all
./scripts/test_correctness.sh
```
This builds `build/scalepsi` and `build/ablation`, executes a full 8-stage dealer-free protocol run at $n = 1{,}024$ (`verified=true`, `threshold_bit=1`), and runs the canonical $n = 65{,}536$ online protocol with downstream SPDZ threshold evaluation.

### Running Component Ablations & Benchmarks
```bash
# Component-level ablations (shared masks, degree-34 checks, Cantor Additive FFT + BLS, GGM trees)
./build/ablation 8 results/ablation_suite.json

# Two-container Docker network benchmarks (LAN / WAN-100M / WAN-50M via tc netem)
python3 scripts/rebench_fast_online.py
python3 scripts/bench_sota.py
python3 scripts/bench_fill_table4.py all

# Regenerate all paper vector figures from raw JSON logs
python3 scripts/plot_ccs_figures.py
```

### Active Deviation Testing (11 Fault Injection Cases)
```bash
./scripts/exp7_faults.sh
```
Tests active deviations across all 8 protocol stages—including Stage 1 audit syndrome, Stage 2 fold/trial/restriction, Stage 3 left commitment and MAC-valid forged Stage 3 powers (`power_chain`), Stage 6 Alice/Bob degree-34 proofs, Stage 7 zero-test MAC, Stage 8 return proof, and Stage 8 refresh seed—confirming immediate abort before output release.

---

## 2. Lean 4.19 Mechanization

The `lean/` directory contains 83 Lean 4.19 modules mechanizing the core algebraic, probabilistic, and compositional lemmas (audit chaining, surviving-mass recursion, Carter–Wegman dual-group smoothing, mixed-height joint projection, abstract frame-to-record parser refinement, and final release composition).

```bash
cd lean
lake build
```
Every one of the 41 audited declarations depends exclusively on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 3. Standalone Executable Verification

The `code/` directory contains the analytical message schedule (`message_sizes.csv`) and replays the exact protocol dimensions and concrete error ledger:
- `check_tables.py` & `bound43.py`: outward-rounded exact rational / high-precision concrete error budget verifying Theorem 2.1 ($< \mathrm{Adv}^{+}_{\mathrm{DDH}}(\mathcal{B}) + 6.403 \times 10^{-13}$).
- `registration43.py`: replays all 740,896 registration row positions (68.9M bitwise correlation equations) and 1,076,816 window cursor labels.
- `recheck42.py` / `recheck43.py`: exhaustive $\mathbb{F}_4$ surviving-mass check across 266,496 positive-mass atoms and full 84,085-frame / 83,909-record receiver state-machine traversal.

---

## License

See [LICENSE](LICENSE) for details.
