# WeakMemCert (`v1.0.0`)

**Proof-Carrying KAT Weak-Memory SC-Robustness Verifier, Coarser-DPOR Explorer & Minimal-Fence Synthesizer**

[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](LICENSE)
[![Data & Proofs: CC0-1.0](https://img.shields.io/badge/Proofs%20%26%20Vectors-CC0--1.0-lightgrey.svg)](LICENSE-DATA-CC0)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-green.svg)](lean/lean-toolchain)
[![CPU Only](https://img.shields.io/badge/GPU-0%20B%20Strict%20CPU-informational.svg)](#reproduction-commands)

`WeakMemCert` unifies prefix-closed **Kleene Algebra with Tests (KAT)** weak-memory robustness verification ([arXiv:2611.22663](https://arxiv.org/abs/2611.22663)), **coarser DPOR equivalence quotienting** ([arXiv:2611.18069](https://arxiv.org/abs/2611.18069)), $O(\Delta)$ decremental **`DRed` bad-cycle retraction**, **Z3 Optimize exact minimum-cost fence / atomic-ordering synthesis**, and **4-way semantic-fidelity refinement** ([arXiv:2610.08144](https://arxiv.org/abs/2610.08144)) into a zero-GPU, zero-TCB proof-carrying concurrency verification stack.

---

## Key Contributions & Verified Guarantees

1. **Pure-`Init` Lean `4.37.0` 5-Module Proof Tower (`62` Audited Public Theorems, `0` Mathlib):**
   - `lean/WeakMemCert/KATMemoryCore.lean` (`10` theorems): Finite execution graphs, structural `AdjMat` transitive closure, KAT prefix-closedness guard (`isPrefixClosedModel`), `6` canonical prefix-closed models (`TSO`, `PSO`, `RA`, `RC11`, `ARMv8-MCA`, `OCaml`), and fail-closed rejection of non-prefix-closed `RLX` (`UNDECIDABLE_MODEL_REJECTED`).
   - `lean/WeakMemCert/RobustnessAndFences.lean` (`25` theorems): `WM1` (`TSO` `SB` dual-fence SC-robustness + `BUG1`/`BUG1b` refutations), `WM2` (`RA`/`RC11`/`ARMv8-MCA` `MP` closing `BUG2`), `WM3` (`RC11` `SeqCst` closing `IRIW` vs. `RA` non-MCA allowance `BUG3`), `WM4` (`RC11` no-thin-air closing `LB`/`OOTA` `BUG4`), `PSO` `W→W` `SFENCE` fencing, `RC11` non-atomic data-race UB rejection, `OCaml 5` atomic restoration, partial `Acquire`-only RMW rejection, and `WM5a` (fence-lattice monotonicity, upward-closedness, and minimal cut-set optimality).
   - `lean/WeakMemCert/DRedCycleSoundness.lean` (`9` theorems): $O(\Delta)$ decremental `DRed` edge retraction, unaffected reachability preservation, zero-ghost-cycle soundness, alternate-cycle survival, and exact parity with full transitive-closure recomputation.
   - `lean/WeakMemCert/CoarserDPORQuotient.lean` (`8` theorems): Mazurkiewicz vs. `(RF, CO)` equivalence, `WM5b` (exact preservation of `fr`, `eco`, `SC`-acyclicity, and KAT consistency), and constructive `BUG5` refutation of unsound `RF`-only over-coarsening.
   - `lean/WeakMemCert/InhabitationAndRefinement.lean` (`10` theorems): Constructive non-vacuity inhabitation witnesses (`WM1`–`WM5b`, `KeyMend` handshake) + executable golden-vector suite shared directly with `lean/EmitGoldenVectors.lean`.
   - **Axiom Audit (`lean/VerifyAxioms.lean`):** `62 / 62` audited public theorems — `61 / 62` depend on `[]` (literally zero axioms), `1 / 62` depends solely on `[propext]`; **`0` `sorryAx`, `0` `native_decide`, `0` `bv_decide`, `0` `grind`, `0` `Lean.ofReduceBool`, `0` `Classical.choice`**.
   - **Kernel-Elaboration Negative Controls (`lean/neg/neg_01..neg_10.lean`):** `10 / 10` false claims (`BUG1`, `BUG1b`, `BUG2`–`BUG5`, `PSO` `W→W`, non-prefix-closed model, `Acquire`-only RMW, forged `DRed` retraction) fail strictly on Lean kernel elaboration (`rc = 1`).
2. **Z3 Symbolic Verification & Exact Minimal-Fence Synthesis (`proofs/symbolic/verify_weakmemcert_z3.py`, `src/weakmemcert/z3_synth.py`):**
   - `21 / 21` standalone Z3 `5.5.0` checks (`WM1`–`WM5b` SAT anti-vacuity + UNSAT negation, `BUG1`–`BUG5` concrete witnesses, `PSO` `W→W`, partial `Acquire`-only RMW, `DRed` alternate-cycle survival, and Z3 `Optimize` minimal-cost proofs).
   - Multi-execution CEGIS minimal-fence synthesizer under `WM5a` upward-closedness: passes **`24 / 24`** litmus & lock-free benchmarks across all **14 protocols** (`SB`, `MP`, `LB`, `IRIW`, `WRC`, `ISA2`, `RWC`, `2+2W`, `Dekker`, `Peterson`, `Seqlock`, `SPSC`, `Treiber`, `Chase-Lev`) and all **6 KAT models** (`TSO`, `PSO`, `RA`, `RC11`, `ARMv8-MCA`, `OCaml`). Notably discovers that `WRC` on `RA` requires only `2` upgrades (`w2_rel`, `r3_acq`, exploiting `fr ; rf ⊆ eco`), halving naive 4-upgrade annotation cost, while multi-trace `Peterson` on `TSO` strictly requires dual `MFENCE` across both symmetric `turn` coherence orders.
3. **4-Way Semantic-Fidelity Refinement (`artifacts/golden_vectors.json` + `.sha256`):**
   - `100%` bit-for-bit agreement across **Pure-`Init` Lean `4.37.0`** ↔ **Compiled Zero-Dep C++20/AVX-512F DLL (`csrc/weakmemcert_core.cpp`)** ↔ **Pure-Python/Z3 Reference Engine** ↔ **Live Compiled C++20 `<atomic>` Litmus Harness (`csrc/litmus_runner.cpp`)** on all `24` KAT golden cases, `3` `DRed` cases, `1` `BUG5` DPOR case, `4` `SB` fence-opt cases, and canonical FIPS 180-4 SHA-256 certificate digests.
   - Emits standalone zero-TCB Pure-`Init` Lean `4.37.0` per-program certificates (`src/weakmemcert/lean_emitter.py`) binding the 256-bit canonical SHA-256 digest (`certShaW0..W3`) and verified by `lake env lean`.
4. **Drop-In Python Shim, Read-Only Rust/C++20 Source Auditor, CLI & Zero-Dep MCP JSON-RPC 2.0 Adapter:**
   - Public Python API (`verify_robustness`, `synthesize_minimal_fences`, `audit_rust_or_cpp_source`, `emit_lean_certificate`, `audit_dpor_quotient`, `audit_dred_retraction`, `verify_cert_digest`, `check_custom_kat_model`), CLI (`weakmemcert {check,repair,dpor-ratio,audit-source,cert-verify,mcp-serve}`), and zero-dependency MCP JSON-RPC 2.0 server (`WeakMemCertMCPServer`).

---

## Verified Phase-1 Receipts (`artifacts/phase1_report.json`, Strictly `0 B` GPU)

Measured on Windows x86-64 (AMD Ryzen 7 9800X3D with runtime AVX-512F, MSVC VS 2022 BuildTools `/O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /W3`, `CUDA_VISIBLE_DEVICES=-1`):

### Cohort A — 4-Way Parity, `24 / 24` Benchmarks & Live `<atomic>` Hardware Litmus

| Live C++20 `<atomic>` Litmus Test (`40,000` iters; `IRIW` `20,000`) | Weak Outcomes Observed | Allowed on x86-TSO? | Sound Subset? |
| :--- | :---: | :---: | :---: |
| `SB_unfenced` (relaxed store-buffering) | `3,878 / 40,000` | Yes (`BUG1`) | Pass |
| `SB_dual_mfence` (`WM1` certified repair) | `0 / 40,000` | No | Pass |
| `MP_rel_acq` (`WM2` Release/Acquire) | `0 / 40,000` | No | Pass |
| `LB_relaxed_tso_rc11` (`WM4` no-thin-air) | `0 / 40,000` | No | Pass |
| `IRIW_seq_cst` (`WM3` `SeqCst`) | `0 / 20,000` | No | Pass |
| `KeyMend_acqrel_handshake` (`AcqRel`/`Release`/`Acquire`) | `0 / 40,000` | No | Pass |

- **Golden-Vector 4-Way Parity:** `24 / 24` KAT cases, `3 / 3` `DRed` cases, `1 / 1` `BUG5` case, `4 / 4` `SB` fence-opt cases, `0` mismatches; raw LF SHA-256 `df832da4f6cfbcbf32609acc8caa22a3ad7bf0f775eb79d946fdf53375f4b35c` identical across Lean `4.37.0`, Python, and C++20 DLL.
- **Litmus & Lock-Free Synthesis:** `24 / 24` pass across `14` protocols and `6` KAT models, with `100%` C++20/AVX-512F `cert_sha256` match and verified standalone Lean `4.37.0` certificate (`0` disallowed axioms).

### Cohort B — Coarser-DPOR Ratios, Read-Only Rust Audit & Quiescent AVX-512F Speedup

| DPOR Workload | Linearizations | Mazurkiewicz | Coarser `(RF, FR, CO_active)` | Reduction Ratio | Missed Violations | `RF`-Only Unsound Merges |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `W5_R1_Overwrite` | `720` | `720` | `81` | **`8.8889x`** | `0` | `6` (rejected) |
| `W4_R1_Overwrite` | `120` | `120` | `33` | **`3.6364x`** | `0` | `5` (rejected) |
| `W3_R1_SameLoc` | `24` | `24` | `13` | **`1.8462x`** | `0` | `4` (rejected) |
| `MP_MultiWriter` | `30` | `9` | `8` | **`1.125x`** | `0` | `4` (rejected) |
| `W2_R2_SameLoc` | `24` | `18` | `17` | `1.0588x` | `0` | `9` (rejected) |
| `2Plus2W_TwoLoc` | `6` | `3` | `3` | `1.0x` | `0` | `1` (rejected) |
| `SB_TwoThreads` | `6` | `3` | `3` | `1.0x` | `0` | `0` |

- **Read-Only Live Rust Atomic Audit (`inject.rs`, `11` atomic operations across `CLIPBOARD_RESTORE_GEN` & `LAST_KEYMEND_CLIP_SEQ`, `zero_writes_verified = true`):** Certified SC-robust under `TSO`, `RA`, `RC11`, and `ARMv8-MCA` as written; an in-memory synthetic `Ordering::Relaxed` downgrade fails closed across `RA`/`RC11`/`ARMv8-MCA` and synthesizes the minimal cost-`2` repair (`pub_release` + `cons_acquire`).
- **Quiescent Ryzen 7 9800X3D AVX-512F vs. Pure-Python Speedup (median of `7` sweeps, `100%` 64×64 matrix parity):**
  - 64-Event Bitset Transitive Closure (`32` graphs): **`327.02 ns/graph`** (C++20/AVX-512F) vs. **`136,845.31 ns/graph`** (Python) — **`418.47x` speedup**.
  - 24-Benchmark Full KAT Evaluation: **`1,838.83 ns/graph`** (C++20/AVX-512F) vs. **`30,609.17 ns/graph`** (Python) — **`16.65x` speedup**.

### Cohort C — `12 / 12` Adversarial Red-Team Matrix (Drop-In Shim & MCP Adapter)

All `12 / 12` adversarial attacks (`ATK-01` unfenced `SB` `TSO`, `ATK-02` 1-fence `SB` `TSO`, `ATK-03` relaxed `MP` `RA`, `ATK-04` `RA` `IRIW` without `SeqCst`, `ATK-05` `RLX` `LB`/`OOTA` cycle, `ATK-06` custom non-prefix-closed KAT model, `ATK-07` unsound `RF`-only DPOR quotient `BUG5`, `ATK-08` unfenced `W→W` `MP` under `PSO`, `ATK-09` `RC11` non-atomic data race, `ATK-10` partial `Acquire`-only RMW claiming `Release`, `ATK-11` 1-bit tampered `RobustCert` SHA-256 and `golden_vectors.json`, `ATK-12` forged `DRed` retraction hiding a surviving cycle) fail closed (`accepted = false`, `FAIL_CLOSED:*` badge, MCP `isError = true`) across **both** the drop-in shim and the MCP JSON-RPC 2.0 adapter.

---

## Reproduction Commands

```powershell
# Strictly 0 B GPU environment
$env:CUDA_VISIBLE_DEVICES = '-1'
$env:HIPPO_TELEMETRY = '0'
$env:CONNECTOME_DISABLE_LEDGER = '1'
$env:PYTHONUTF8 = '1'

# 1. Install Python dependencies (Python 3.14 + uv)
uv sync --python 3.14

# 2. Pure-Init Lean 4.37.0 build, axiom audit, golden vectors & 10 negative controls (sequential!)
lake -d lean build WeakMemCert
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean

# 3. Standalone Z3 symbolic proof suite (21/21 checks)
uv run --no-sync python proofs/symbolic/verify_weakmemcert_z3.py

# 4. Compile zero-dep C++20/AVX-512F DLL & live <atomic> litmus runner (VS 2022 BuildTools)
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /LD /W3 csrc\weakmemcert_core.cpp /Fe:artifacts\build\weakmemcert_core.dll /Fo:artifacts\build\weakmemcert_core.obj && cl /nologo /O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /W3 csrc\litmus_runner.cpp /Fe:artifacts\build\litmus_runner.exe /Fo:artifacts\build\litmus_runner.obj'

# 5. Run all 3 benchmark & red-team cohorts -> artifacts/phase1_report.json
uv run --no-sync python -m bench.run_all_cohorts --litmus-iters 40000

# 6. Full test, lint, and static typecheck suite
uv run --no-sync pytest -v
uv run --no-sync ruff check
uv run --no-sync ty check
```

---

## Authorship, Licensing & Non-Affiliation Disclaimer

- **Author:** Jordan D. Endres (Independent Researcher, ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X))
- **Code License:** MIT License — see [LICENSE](LICENSE)
- **Proofs, Golden Vectors & Benchmark Data License:** CC0 1.0 Universal — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0)
- **Citation:** See [CITATION.cff](CITATION.cff) and [codemeta.json](codemeta.json)

*Disclaimer:* This is an independent research project by Jordan D. Endres. It is not affiliated with, endorsed by, sponsored by, or developed in collaboration with Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
