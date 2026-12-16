"""Cohort A — 4-Way Semantic-Fidelity Parity & 24-Benchmark Litmus / Lock-Free Suite.

Verifies:
  1. 100% 4-way bit-for-bit parity (Pure-Init Lean 4.37.0 <-> C++20/AVX-512F DLL <->
     Pure-Python/Z3 <-> Live compiled C++20 <atomic> litmus harness).
  2. 24/24 litmus & lock-free benchmarks across all 14 protocols (SB, MP, LB, IRIW, WRC,
     ISA2, RWC, 2+2W, Dekker, Peterson, Seqlock, SPSC, Treiber, Chase-Lev) and all 6
     prefix-closed KAT models (TSO, PSO, RA, RC11, ARMv8-MCA, OCaml) with certified
     minimum-cost repairs cross-checked by the C++20/AVX-512F DLL.
  3. Standalone zero-TCB Pure-Init Lean 4.37.0 per-program certificate emission & kernel check.
"""

from __future__ import annotations

import json
import tempfile
from pathlib import Path
from typing import Any

from weakmemcert.ir import (
    CheckVerdict,
    FenceKind,
    ModelKind,
    build_benchmark_suite_24,
    make_sb_graph,
)
from weakmemcert.lean_emitter import verify_emitted_lean_certificate, write_lean_certificate
from weakmemcert.native_bridge import get_native_core
from weakmemcert.verify import verify_golden_vectors_4way
from weakmemcert.z3_synth import synthesize_minimal_fences_z3


def run_cohort_a(
    run_live_litmus: bool = True,
    litmus_iters: int = 30_000,
    verify_sample_lean_cert: bool = True,
) -> dict[str, Any]:
    """Execute Cohort A and return a structured, JSON-serializable report."""
    parity = verify_golden_vectors_4way(
        run_live_litmus=run_live_litmus,
        litmus_iters=litmus_iters,
    )

    native = get_native_core()
    suite = build_benchmark_suite_24()
    bench_rows: list[dict[str, Any]] = []
    models_covered: set[str] = set()
    protocols_covered: set[str] = set()

    for b in suite:
        models_covered.add(b.model.to_str())
        protocols_covered.add(b.protocol)
        syn = synthesize_minimal_fences_z3(
            b.graph,
            b.model,
            b.repair_slots,
            extra_graphs=b.extra_graphs,
        )
        cpp_repaired = native.eval_kat_graph(syn.repaired_graph, b.model)
        native_cert_match = (
            cpp_repaired.verdict == CheckVerdict.ROBUST
            and (not cpp_repaired.has_data_race)
            and cpp_repaired.cert_sha256 == syn.cert_sha256
        )
        initially_robust = syn.initial_verdict == CheckVerdict.ROBUST
        repaired_ok = syn.repaired_verdict == CheckVerdict.ROBUST
        row_pass = (
            initially_robust == b.expected_initially_robust
            and repaired_ok == b.expected_repairable
            and syn.total_cost == b.expected_min_cost
            and syn.optimality_verified
            and native_cert_match
        )
        bench_rows.append(
            {
                "bench_id": b.bench_id,
                "protocol": b.protocol,
                "model": b.model.to_str(),
                "status": syn.status,
                "initially_robust": initially_robust,
                "repaired_robust": repaired_ok,
                "min_cost": syn.total_cost,
                "expected_min_cost": b.expected_min_cost,
                "selected_slots": [s.slot_id for s in syn.selected_slots],
                "optimality_verified": syn.optimality_verified,
                "explored_candidates": syn.explored_candidates,
                "native_cert_match": native_cert_match,
                "cert_sha256": syn.cert_sha256,
                "pass": row_pass,
            }
        )

    passed_count = sum(1 for r in bench_rows if r["pass"])

    sample_cert_report: dict[str, Any] = {"checked": False, "verified": True}
    if verify_sample_lean_cert:
        repaired_sb = make_sb_graph(FenceKind.MFENCE, FenceKind.MFENCE)
        with tempfile.TemporaryDirectory(prefix="wmc_cert_") as td:
            cpath = Path(td) / "SB_TSO_Repaired_Cert.lean"
            art = write_lean_certificate(
                repaired_sb,
                ModelKind.TSO,
                cpath,
                cert_name="SB_TSO_Repaired",
            )
            lake_res = verify_emitted_lean_certificate(cpath)
            sample_cert_report = {
                "checked": True,
                "cert_name": art.cert_name,
                "verdict": art.verdict.to_str(),
                "cert_sha256": art.cert_sha256,
                "verified": bool(lake_res["verified"]),
                "disallowed_axioms": lake_res["disallowed_axioms"],
            }

    cohort_pass = (
        bool(parity["all_pass"])
        and passed_count == len(suite) == 24
        and len(models_covered) == 6
        and len(protocols_covered) == 14
        and bool(sample_cert_report["verified"])
    )

    return {
        "cohort": "A",
        "pass": cohort_pass,
        "four_way_parity": parity,
        "benchmarks_total": len(suite),
        "benchmarks_passed": passed_count,
        "models_covered": sorted(models_covered),
        "protocols_covered": sorted(protocols_covered),
        "sample_emitted_lean_cert": sample_cert_report,
        "benchmarks": bench_rows,
    }


if __name__ == "__main__":
    rep = run_cohort_a()
    print(json.dumps(rep, indent=2))
    raise SystemExit(0 if rep["pass"] else 1)
