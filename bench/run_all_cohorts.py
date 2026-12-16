"""WeakMemCert v1.0.0 — Unified 3-Cohort Benchmark & Red-Team Runner.

Executes Cohort A, Cohort B, and Cohort C sequentially (0 B GPU) and emits
deterministic LF-encoded `artifacts/phase1_report.json`.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
from pathlib import Path
from typing import Any

from bench.cohort_a_litmus_and_parity import run_cohort_a
from bench.cohort_b_dpor_keymend_avx512 import run_cohort_b
from bench.cohort_c_redteam_12atk import run_cohort_c
from weakmemcert.native_bridge import repo_root


def run_all_cohorts(
    keymend_path: Path | None = None,
    litmus_iters: int = 30_000,
    out_path: Path | None = None,
) -> dict[str, Any]:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    os.environ["HIPPO_TELEMETRY"] = "0"
    os.environ["CONNECTOME_DISABLE_LEDGER"] = "1"
    os.environ["PYTHONUTF8"] = "1"

    cohort_a = run_cohort_a(
        run_live_litmus=True,
        litmus_iters=litmus_iters,
        verify_sample_lean_cert=True,
    )
    cohort_b = run_cohort_b(keymend_path=keymend_path)
    cohort_c = run_cohort_c()

    all_pass = bool(cohort_a["pass"]) and bool(cohort_b["pass"]) and bool(cohort_c["pass"])
    report: dict[str, Any] = {
        "schema_version": "weakmemcert.phase1_report.v1",
        "version": "1.0.0",
        "gpu_budget_bytes": 0,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", "-1"),
        "platform": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python_version": platform.python_version(),
        },
        "all_cohorts_pass": all_pass,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    target = out_path or (repo_root() / "artifacts" / "phase1_report.json")
    target.parent.mkdir(parents=True, exist_ok=True)
    with target.open("w", encoding="utf-8", newline="\n") as fh:
        json.dump(report, fh, indent=2)
        fh.write("\n")
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Run all 3 WeakMemCert v1.0.0 cohorts.")
    parser.add_argument("--keymend-path", type=Path, default=None)
    parser.add_argument("--litmus-iters", type=int, default=30_000)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args()

    rep = run_all_cohorts(
        keymend_path=args.keymend_path,
        litmus_iters=args.litmus_iters,
        out_path=args.out,
    )
    summary = {
        "all_cohorts_pass": rep["all_cohorts_pass"],
        "cohort_a_pass": rep["cohort_a"]["pass"],
        "cohort_a_benchmarks": (
            f"{rep['cohort_a']['benchmarks_passed']}/{rep['cohort_a']['benchmarks_total']}"
        ),
        "cohort_a_sample_lean_cert": rep["cohort_a"]["sample_emitted_lean_cert"]["verified"],
        "cohort_b_pass": rep["cohort_b"]["pass"],
        "cohort_b_dpor_max_ratio": rep["cohort_b"]["coarser_dpor"][
            "max_rf_co_vs_mazurkiewicz_ratio"
        ],
        "cohort_b_keymend_mode": rep["cohort_b"]["keymend_readonly_audit"]["mode"],
        "cohort_b_keymend_robust": rep["cohort_b"]["keymend_readonly_audit"][
            "original_all_models_robust"
        ],
        "cohort_b_keymend_downgrade_caught": rep["cohort_b"]["keymend_readonly_audit"][
            "synthetic_relaxed_downgrade_caught"
        ],
        "cohort_b_tc_avx512_speedup_x": rep["cohort_b"]["avx512_benchmark"]["tc_64event_speedup_x"],
        "cohort_b_kat_avx512_speedup_x": rep["cohort_b"]["avx512_benchmark"][
            "kat_24bench_speedup_x"
        ],
        "cohort_c_pass": rep["cohort_c"]["pass"],
        "cohort_c_blocked": (
            f"{rep['cohort_c']['attacks_blocked']}/{rep['cohort_c']['attacks_total']}"
        ),
    }
    print(json.dumps(summary, indent=2))
    return 0 if rep["all_cohorts_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
