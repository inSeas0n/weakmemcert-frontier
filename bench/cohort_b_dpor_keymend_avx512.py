"""Cohort B — Coarser-DPOR Ratios, Read-Only KeyMend Audit & Quiescent AVX-512F Benchmark.

Measures:
  1. Exact Mazurkiewicz vs (RF, CO) DPOR equivalence class reduction ratios across 6
     workloads (arXiv:2611.18069) + 0 missed violations + BUG5 RF-only rejection.
  2. Strictly read-only audit of live Rust atomics in KeyMend's `inject.rs` (supplied via
     `WEAKMEMCERT_KEYMEND_INJECT_RS` env var or `--keymend-path`, falling back to
     `SYNTHETIC_KEYMEND_HANDSHAKE_RS` in isolated CI): verifies SC-robustness as written
     across TSO/RA/RC11/ARMv8-MCA, proves 0 disk writes (identical mtime/SHA-256), and
     verifies fail-closed counterexample + minimal repair on an in-memory Relaxed downgrade.
  3. Quiescent Ryzen 7 9800X3D C++20/AVX-512F DLL vs Pure-Python speedup (median of R=7
     sweeps on both 64-event transitive closure and 24-graph KAT evaluation, asserting exact
     checksum parity and runtime AVX-512F support).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import statistics
import time
from pathlib import Path
from typing import Any

from weakmemcert.coarser_dpor import (
    analyze_coarser_dpor,
    build_bug5_pair,
    build_standard_dpor_workloads,
    guard_dpor_quotient,
    verify_rf_co_exactness_exhaustive,
)
from weakmemcert.ir import (
    ModelKind,
    build_benchmark_suite_24,
    eval_kat_graph_py,
    has_diag_bits,
    tc_bits,
)
from weakmemcert.native_bridge import get_native_core
from weakmemcert.source_extractor import (
    SYNTHETIC_KEYMEND_HANDSHAKE_RS,
    audit_source_file_readonly,
    audit_source_text,
    downgrade_source_to_relaxed,
)


def _deterministic_64event_graphs(count: int = 32) -> list[list[int]]:
    """Generate deterministic 64-event sparse directed graphs for AVX-512F vs Python TC bench."""
    graphs: list[list[int]] = []
    for g_idx in range(count):
        rows = [0] * 64
        # Structured 4-thread x 16-event execution DAG + cross-thread edges (non-trivial TC)
        for t in range(4):
            base = t * 16
            for step in range(15):
                rows[base + step] |= 1 << (base + step + 1)
        # Add deterministic cross-thread rf/co/fr-like edges
        seed = (g_idx + 1) * 2654435761
        for k in range(28):
            seed = (seed * 1664525 + 1013904223) & 0xFFFFFFFF
            u = seed % 64
            v = ((seed >> 8) + k * 7 + g_idx) % 64
            if u != v:
                rows[u] |= 1 << v
        graphs.append(rows)
    return graphs


def _run_avx512_vs_python_bench(repeats_sweeps: int = 7) -> dict[str, Any]:
    native = get_native_core()
    cpu_feat = native.cpu_features()

    # Benchmark 1: 64-event transitive closure batch (32 graphs)
    tc_graphs = _deterministic_64event_graphs(32)
    tc_cpp_repeats = 200
    tc_py_repeats = 2

    # Warmup & exact 64x64 bit-for-bit parity check across all 32 graphs + batch checksum
    _, chk_cpp_warm = native.bench_batch_tc(tc_graphs, 64, 5)
    py_chk_single = 0
    full_matrix_parity = True
    for rows in tc_graphs:
        out_py = tc_bits(rows, 64)
        out_cpp = native.tc_bitset64(rows, 64)
        if out_py != out_cpp:
            full_matrix_parity = False
        py_chk_single ^= (out_py[0] + int(has_diag_bits(out_py, 64))) & 0xFFFFFFFFFFFFFFFF
    _, chk_cpp_one = native.bench_batch_tc(tc_graphs, 64, 1)
    tc_parity_ok = (
        full_matrix_parity and (chk_cpp_one == py_chk_single) and (chk_cpp_warm == py_chk_single)
    )

    cpp_tc_ns_per_graph: list[float] = []
    py_tc_ns_per_graph: list[float] = []
    for _ in range(repeats_sweeps):
        ns_cpp, _ = native.bench_batch_tc(tc_graphs, 64, tc_cpp_repeats)
        cpp_tc_ns_per_graph.append(ns_cpp / (len(tc_graphs) * tc_cpp_repeats))

        t0 = time.perf_counter_ns()
        acc = 0
        for _ in range(tc_py_repeats):
            for rows in tc_graphs:
                out = tc_bits(rows, 64)
                acc ^= out[0]
        ns_py = time.perf_counter_ns() - t0
        _ = acc
        py_tc_ns_per_graph.append(ns_py / (len(tc_graphs) * tc_py_repeats))

    med_cpp_tc_ns = statistics.median(cpp_tc_ns_per_graph)
    med_py_tc_ns = statistics.median(py_tc_ns_per_graph)
    tc_speedup = med_py_tc_ns / med_cpp_tc_ns if med_cpp_tc_ns > 0 else 0.0

    # Benchmark 2: Full 24-benchmark KAT evaluation batch
    suite = build_benchmark_suite_24()
    kat_graphs = [b.graph for b in suite]
    kat_models = [b.model for b in suite]
    kat_cpp_repeats = 100
    kat_py_repeats = 5

    # Warmup
    native.bench_batch_kat(kat_graphs, kat_models, 5)
    cpp_kat_ns_per_graph: list[float] = []
    py_kat_ns_per_graph: list[float] = []
    for _ in range(repeats_sweeps):
        ns_cpp, _ = native.bench_batch_kat(kat_graphs, kat_models, kat_cpp_repeats)
        cpp_kat_ns_per_graph.append(ns_cpp / (len(kat_graphs) * kat_cpp_repeats))

        t0 = time.perf_counter_ns()
        v_acc = 0
        for _ in range(kat_py_repeats):
            for g, m in zip(kat_graphs, kat_models, strict=True):
                res = eval_kat_graph_py(g, m)
                v_acc ^= int(res.verdict)
        ns_py = time.perf_counter_ns() - t0
        _ = v_acc
        py_kat_ns_per_graph.append(ns_py / (len(kat_graphs) * kat_py_repeats))

    med_cpp_kat_ns = statistics.median(cpp_kat_ns_per_graph)
    med_py_kat_ns = statistics.median(py_kat_ns_per_graph)
    kat_speedup = med_py_kat_ns / med_cpp_kat_ns if med_cpp_kat_ns > 0 else 0.0

    return {
        "cpu_features": cpu_feat,
        "sweeps": repeats_sweeps,
        "tc_64event_checksum_parity": tc_parity_ok,
        "tc_64event_cpp_avx512_ns_per_graph": round(med_cpp_tc_ns, 2),
        "tc_64event_python_ns_per_graph": round(med_py_tc_ns, 2),
        "tc_64event_speedup_x": round(tc_speedup, 2),
        "kat_24bench_cpp_avx512_ns_per_graph": round(med_cpp_kat_ns, 2),
        "kat_24bench_python_ns_per_graph": round(med_py_kat_ns, 2),
        "kat_24bench_speedup_x": round(kat_speedup, 2),
        "pass": (
            tc_parity_ok
            and bool(cpu_feat["compiled_avx512f"])
            and bool(cpu_feat["runtime_avx512f"])
            and tc_speedup > 10.0
            and kat_speedup > 10.0
        ),
    }


def _run_keymend_readonly_audit(keymend_path: Path | None) -> dict[str, Any]:
    target_models = (
        ModelKind.TSO,
        ModelKind.RA,
        ModelKind.RC11,
        ModelKind.ARMV8_MCA,
    )
    resolved = keymend_path
    if resolved is None:
        env_p = os.environ.get("WEAKMEMCERT_KEYMEND_INJECT_RS", "").strip()
        if env_p:
            resolved = Path(env_p)

    mode = "synthetic_ci_mirror"
    zero_writes_verified = True
    pre_sha = ""
    post_sha = ""
    pre_mtime_ns = 0
    post_mtime_ns = 0

    if resolved is not None and resolved.is_file():
        mode = "live_readonly_file"
        st_pre = resolved.stat()
        pre_mtime_ns = st_pre.st_mtime_ns
        pre_sha = hashlib.sha256(resolved.read_bytes()).hexdigest()

        orig_rep, raw_text = audit_source_file_readonly(
            resolved,
            language="rust",
            models=target_models,
        )

        st_post = resolved.stat()
        post_mtime_ns = st_post.st_mtime_ns
        post_sha = hashlib.sha256(resolved.read_bytes()).hexdigest()
        zero_writes_verified = (pre_sha == post_sha) and (pre_mtime_ns == post_mtime_ns)
        audited_label = resolved.name
    else:
        raw_text = SYNTHETIC_KEYMEND_HANDSHAKE_RS
        pre_sha = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
        post_sha = pre_sha
        orig_rep = audit_source_text(
            raw_text,
            language="rust",
            models=target_models,
            source_name="inject.rs (synthetic mirror)",
        )
        audited_label = "inject.rs (synthetic mirror)"

    # Synthetic in-memory Relaxed downgrade (strictly 0 disk writes!)
    downgraded_src = downgrade_source_to_relaxed(raw_text)
    dg_rep = audit_source_text(
        downgraded_src,
        language="rust",
        models=target_models,
        source_name=f"{audited_label}#relaxed_downgrade",
    )

    ra_dg = dg_rep.per_model["ra"]
    rc11_dg = dg_rep.per_model["rc11"]
    arm_dg = dg_rep.per_model["armv8_mca"]
    downgrade_caught = (
        (not dg_rep.all_models_robust)
        and (not bool(ra_dg["robust"]))
        and (not bool(rc11_dg["robust"]))
        and (not bool(arm_dg["robust"]))
        and ra_dg["synthesis_status"] == "REPAIRED_OPTIMAL"
        and rc11_dg["synthesis_status"] == "REPAIRED_OPTIMAL"
    )

    passed = (
        orig_rep.all_models_robust
        and zero_writes_verified
        and downgrade_caught
        and "CLIPBOARD_RESTORE_GEN" in orig_rep.symbols
        and "LAST_KEYMEND_CLIP_SEQ" in orig_rep.symbols
    )
    return {
        "mode": mode,
        "source_label": audited_label,
        "source_sha256": orig_rep.source_sha256,
        "zero_writes_verified": zero_writes_verified,
        "protocol_pattern": orig_rep.protocol_pattern,
        "symbols": list(orig_rep.symbols),
        "operation_count": orig_rep.operation_count,
        "original_all_models_robust": orig_rep.all_models_robust,
        "original_per_model": orig_rep.per_model,
        "synthetic_relaxed_downgrade_caught": downgrade_caught,
        "synthetic_relaxed_downgrade_per_model": dg_rep.per_model,
        "pass": passed,
    }


def run_cohort_b(keymend_path: Path | None = None) -> dict[str, Any]:
    """Execute Cohort B: Coarser-DPOR + Read-Only KeyMend Audit + Quiescent AVX-512F bench."""
    workloads = build_standard_dpor_workloads()
    dpor_rows = [analyze_coarser_dpor(w).__dict__ for w in workloads]
    bug5_a, bug5_b = build_bug5_pair()
    bug5_rf_only = guard_dpor_quotient([bug5_a, bug5_b], ModelKind.TSO, quotient_mode="rf_only")
    bug5_rf_co = guard_dpor_quotient([bug5_a, bug5_b], ModelKind.TSO, quotient_mode="rf_co")
    wm5b_exhaustive_ok = verify_rf_co_exactness_exhaustive(num_writes=3)

    max_ratio = max(float(r["rf_co_vs_mazurkiewicz_ratio"]) for r in dpor_rows)
    dpor_pass = (
        all(int(r["missed_violations_rf_co"]) == 0 for r in dpor_rows)
        and max_ratio > 1.5
        and (not bool(bug5_rf_only["accepted"]))
        and int(bug5_rf_only["bug5_conflicts_detected"]) >= 1
        and bool(bug5_rf_co["accepted"])
        and int(bug5_rf_co["quotient_classes"]) == 2
        and wm5b_exhaustive_ok
    )

    keymend_rep = _run_keymend_readonly_audit(keymend_path)
    avx_rep = _run_avx512_vs_python_bench(repeats_sweeps=7)

    cohort_pass = dpor_pass and bool(keymend_rep["pass"]) and bool(avx_rep["pass"])
    return {
        "cohort": "B",
        "pass": cohort_pass,
        "coarser_dpor": {
            "pass": dpor_pass,
            "max_rf_co_vs_mazurkiewicz_ratio": max_ratio,
            "wm5b_exhaustive_3writes_verified": wm5b_exhaustive_ok,
            "bug5_rf_only_guard": bug5_rf_only,
            "bug5_rf_co_guard": bug5_rf_co,
            "workloads": dpor_rows,
        },
        "keymend_readonly_audit": keymend_rep,
        "avx512_benchmark": avx_rep,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="WeakMemCert Cohort B Benchmark")
    parser.add_argument("--keymend-path", type=Path, default=None)
    args = parser.parse_args()
    rep = run_cohort_b(keymend_path=args.keymend_path)
    print(json.dumps(rep, indent=2))
    raise SystemExit(0 if rep["pass"] else 1)
