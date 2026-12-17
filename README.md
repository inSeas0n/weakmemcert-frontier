<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="weakmemcert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal & Tools](https://jordanendres.com/systems#math-abstract) · `Systems & Hardware Verifiers` · Related: [`kernelguard-frontier`](https://github.com/inSeas0n/kernelguard-frontier) · [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [`costcert-frontier`](https://github.com/inSeas0n/costcert-frontier) · [`dred-egglog`](https://github.com/inSeas0n/dred-egglog) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/weakmemcert-frontier) · [Preprint PDF](https://jordanendres.com/papers/weakmemcert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# WeakMemCert (`v1.0.0`)

**Proof-Carrying KAT Weak-Memory SC-Robustness Verifier, Coarser-DPOR Explorer & Minimal-Fence Synthesizer**

[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](LICENSE)
[![Data & Proofs: CC0-1.0](https://img.shields.io/badge/Proofs%20%26%20Vectors-CC0--1.0-lightgrey.svg)](LICENSE-DATA-CC0)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-green.svg)](lean/lean-toolchain)
[![CPU Only](https://img.shields.io/badge/GPU-0%20B%20Strict%20CPU-informational.svg)](#reproduction-commands)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25314320.svg)](https://doi.org/10.5281/zenodo.25314320)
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

### Cohort B & C Highlights

- **Coarser-DPOR Quotienting:** Up to **`8.89×`** state-space reduction (`W5_R1_Overwrite`: `720 -> 81`, `0` missed violations), rejecting all unsound `RF`-only merges (`BUG5`).
- **Quiescent C++20 / AVX-512F Native Core:** **`418.47×`** transitive-closure speedup (`327.02 ns/graph`) and **`16.65×`** full 24-benchmark KAT evaluation speedup (`100%` 64×64 parity).
- **Read-Only Rust Atomic Audit (`inject.rs`):** `11` atomic operations certified SC-robust across `TSO`/`RA`/`RC11`/`ARMv8-MCA` with `0` host writes; synthetic `Relaxed` downgrade fails closed with minimal cost-`2` repair.
- **Cohort C Adversarial Red-Team:** `12 / 12` attacks (`ATK-01`..`ATK-12`) blocked fail-closed across both drop-in shim and MCP JSON-RPC 2.0 adapter.
- Full DPOR ratios, red-team attack breakdown, and native build commands: [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md).

---

## Quick Verification

```bash
export CUDA_VISIBLE_DEVICES=-1 PYTHONUTF8=1
uv sync
lake -d lean build WeakMemCert && lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
uv run --no-sync python proofs/symbolic/verify_weakmemcert_z3.py
uv run --no-sync pytest -v
```

See [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) for the native C++20/AVX-512F + `<atomic>` litmus build and full 3-cohort harness.

---

## Authorship, Licensing & Non-Affiliation Disclaimer

- **Author:** Jordan D. Endres (Independent Researcher, ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X))
- **AI Assistance:** Built with AI engineering assistance from **Gemini 4 Neon xHigh**; all Lean `4.37.0` proofs, Z3 symbolic checks, C++20/AVX-512F kernels, and live `<atomic>` litmus invariants are mechanically verified.
- **Code License:** MIT License — see [LICENSE](LICENSE)
- **Proofs, Golden Vectors & Benchmark Data License:** CC0 1.0 Universal — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0)
- **Citation:** See [CITATION.cff](CITATION.cff) and [codemeta.json](codemeta.json)

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
