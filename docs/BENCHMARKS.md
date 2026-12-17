# `WeakMemCert` (`v1.0.0`) — Detailed Benchmarks, Red-Team Matrix & Reproduction

Measured on Windows x86-64 (AMD Ryzen 7 9800X3D with runtime AVX-512F, MSVC VS 2022 BuildTools `/O2 /EHsc /arch:AVX512 /fp:precise /std:c++20 /W3`, `CUDA_VISIBLE_DEVICES=-1`), recorded in [`artifacts/phase1_report.json`](../artifacts/phase1_report.json).

## Cohort B — Coarser-DPOR Ratios, Read-Only Rust Audit & AVX-512F Speedup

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

## Cohort C — `12 / 12` Adversarial Red-Team Matrix

All `12 / 12` adversarial attacks fail closed (`accepted = false`, `FAIL_CLOSED:*` badge, MCP `isError = true`) across both the drop-in shim and the MCP JSON-RPC 2.0 adapter:

- `ATK-01`: unfenced `SB` `TSO`
- `ATK-02`: 1-fence `SB` `TSO`
- `ATK-03`: relaxed `MP` `RA`
- `ATK-04`: `RA` `IRIW` without `SeqCst`
- `ATK-05`: `RLX` `LB`/`OOTA` cycle
- `ATK-06`: custom non-prefix-closed KAT model
- `ATK-07`: unsound `RF`-only DPOR quotient (`BUG5`)
- `ATK-08`: unfenced `W→W` `MP` under `PSO`
- `ATK-09`: `RC11` non-atomic data race
- `ATK-10`: partial `Acquire`-only RMW claiming `Release`
- `ATK-11`: 1-bit tampered `RobustCert` SHA-256 and `golden_vectors.json`
- `ATK-12`: forged `DRed` retraction hiding a surviving cycle

## Full Reproduction Commands

```bash
export CUDA_VISIBLE_DEVICES=-1 HIPPO_TELEMETRY=0 CONNECTOME_DISABLE_LEDGER=1 PYTHONUTF8=1
uv sync
lake -d lean build WeakMemCert
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run lean/EmitGoldenVectors.lean
uv run --no-sync python proofs/symbolic/verify_weakmemcert_z3.py
mkdir -p artifacts/build
g++ -O2 -std=c++20 -shared -fPIC csrc/weakmemcert_core.cpp -o artifacts/build/weakmemcert_core.dll
g++ -O2 -std=c++20 -pthread csrc/litmus_runner.cpp -o artifacts/build/litmus_runner.exe
uv run --no-sync python -m bench.run_all_cohorts --litmus-iters 40000
uv run --no-sync pytest -v
uv run --no-sync ruff check
uv run --no-sync ty check
```
