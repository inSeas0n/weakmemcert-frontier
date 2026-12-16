"""WeakMemCert v1.0.0 — 4-Way Semantic-Fidelity Verifier & Certificate Digest Guard.

Closes the SCI = infinity gap (arXiv:2610.08144) by verifying 100% bit-for-bit parity across:
  1. Pure-Init Lean 4.37.0 (`artifacts/golden_vectors.json` + `.sha256`)
  2. Compiled Zero-Dep C++20 / AVX-512F DLL (`artifacts/build/weakmemcert_core.dll`)
  3. Pure-Python / Z3 Reference Engine (`src/weakmemcert/ir.py`, `dred_cycles.py`, `z3_synth.py`)
  4. Live Compiled C++20 `<atomic>` Litmus Runner (`artifacts/build/litmus_runner.exe`)
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from weakmemcert.dred_cycles import DRedCycleEngine
from weakmemcert.ir import (
    CheckVerdict,
    ExecGraph,
    FenceKind,
    ModelKind,
    RepairSlot,
    bitrows_to_edges,
    edges_to_bitrows,
    eval_kat_graph_py,
    make_sb_graph,
    tc_bits,
)
from weakmemcert.native_bridge import get_native_core, repo_root, run_litmus_runner
from weakmemcert.z3_synth import synthesize_minimal_fences_z3


def verify_golden_sha256(
    golden_json_path: Path | None = None,
    golden_sha_path: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed SHA-256 check on `golden_vectors.json` using both Python and C++20 DLL."""
    root = repo_root()
    jpath = golden_json_path or (root / "artifacts" / "golden_vectors.json")
    spath = golden_sha_path or (root / "artifacts" / "golden_vectors.sha256")
    raw = jpath.read_bytes()
    py_sha = hashlib.sha256(raw).hexdigest()
    native = get_native_core()
    cpp_sha = native.sha256(raw)
    recorded = spath.read_text(encoding="utf-8").strip().split()[0].lower()
    ok = (py_sha == recorded) and (cpp_sha == recorded)
    return {
        "verified": ok,
        "recorded_sha256": recorded,
        "python_sha256": py_sha,
        "cpp_sha256": cpp_sha,
        "status": "VERIFIED" if ok else "TAMPERED_GOLDEN_VECTORS_REJECTED",
    }


def verify_certificate_digest(
    graph: ExecGraph,
    model: ModelKind,
    claimed_sha256: str,
    use_native: bool = True,
) -> dict[str, Any]:
    """Fail-closed verification of a 256-bit canonical `RobustCert` SHA-256 digest (ATK-11)."""
    py_res = eval_kat_graph_py(graph, model)
    expected = py_res.cert_sha256
    cpp_sha = expected
    if use_native:
        cpp_res = get_native_core().eval_kat_graph(graph, model)
        cpp_sha = cpp_res.cert_sha256
    cleaned = claimed_sha256.strip().lower()
    ok = (cleaned == expected) and (cpp_sha == expected)
    return {
        "verified": ok,
        "status": "CERT_VERIFIED" if ok else "TAMPERED_CERT_DIGEST_REJECTED",
        "expected_sha256": expected,
        "cpp_sha256": cpp_sha,
        "claimed_sha256": cleaned,
        "verdict": py_res.verdict.to_str(),
    }


def verify_golden_vectors_4way(
    golden_json_path: Path | None = None,
    golden_sha_path: Path | None = None,
    run_live_litmus: bool = True,
    litmus_iters: int = 25_000,
) -> dict[str, Any]:
    """Run the full 4-way semantic-fidelity check across Lean, C++20/AVX-512F, Python/Z3, Litmus."""
    root = repo_root()
    jpath = golden_json_path or (root / "artifacts" / "golden_vectors.json")
    spath = golden_sha_path or (root / "artifacts" / "golden_vectors.sha256")

    sha_check = verify_golden_sha256(jpath, spath)
    if not sha_check["verified"]:
        return {
            "all_pass": False,
            "sha256_check": sha_check,
            "error": "TAMPERED_GOLDEN_VECTORS_REJECTED",
        }

    data: dict[str, Any] = json.loads(jpath.read_text(encoding="utf-8"))
    native = get_native_core()

    # 1. KAT 24-case 3-way exact parity (Lean <-> C++20/AVX-512F <-> Python)
    kat_mismatches: list[dict[str, Any]] = []
    kat_cases = data["cases"]
    for c in kat_cases:
        g = ExecGraph.from_golden_dict(c)
        model = ModelKind.from_str(str(c["model"]))
        py_res = eval_kat_graph_py(g, model)
        cpp_res = native.eval_kat_graph(g, model)

        lean_fr = tuple((int(u), int(v)) for u, v in c["fr_edges"])
        lean_verdict = CheckVerdict.from_str(str(c["verdict"]))

        checks = {
            "prefix_closed": (
                py_res.prefix_closed == bool(c["prefix_closed"]) == cpp_res.prefix_closed
            ),
            "sc_consistent": (
                py_res.sc_consistent == bool(c["sc_consistent"]) == cpp_res.sc_consistent
            ),
            "model_consistent": (
                py_res.model_consistent == bool(c["model_consistent"]) == cpp_res.model_consistent
            ),
            "weak_violation": (
                py_res.weak_violation == bool(c["weak_violation"]) == cpp_res.weak_violation
            ),
            "verdict": py_res.verdict == lean_verdict == cpp_res.verdict,
            "fr_edges": py_res.fr_edges == lean_fr == cpp_res.fr_edges,
            "cert_sha256_py_vs_cpp": py_res.cert_sha256 == cpp_res.cert_sha256,
            "has_data_race_py_vs_cpp": py_res.has_data_race == cpp_res.has_data_race,
        }
        if not all(checks.values()):
            kat_mismatches.append({"case_id": c["case_id"], "checks": checks})

    # 2. DRed 3-case 3-way exact parity (Lean <-> C++20/AVX-512F <-> Python)
    dred_mismatches: list[dict[str, Any]] = []
    dred_cases = data["dred_cases"]
    for dc in dred_cases:
        n = int(dc["num_events"])
        base_e = [(int(u), int(v)) for u, v in dc["base_edges"]]
        del_e = [(int(u), int(v)) for u, v in dc["del_edges"]]
        lean_tc = tuple((int(u), int(v)) for u, v in dc["dred_tc_edges"])

        eng = DRedCycleEngine(n, base_e)
        rec = eng.retract(del_e)

        base_rows = edges_to_bitrows(n, base_e)
        old_tc_rows = tc_bits(base_rows, n)
        del_rows = edges_to_bitrows(n, del_e)
        cpp_tc_rows = native.dred_retract_bitset64(base_rows, old_tc_rows, del_rows, n)
        cpp_tc_edges = bitrows_to_edges(cpp_tc_rows, n)
        cpp_has_cycle = any((cpp_tc_rows[i] >> i) & 1 for i in range(n))

        ok = (
            rec.exact_parity_with_full_tc
            and rec.dred_has_cycle == bool(dc["dred_has_cycle"]) == cpp_has_cycle
            and eng.tc_edges() == lean_tc == cpp_tc_edges
        )
        if not ok:
            dred_mismatches.append({"name": dc["name"]})

    # 3. DPOR BUG5 exact parity (Lean <-> C++20/AVX-512F <-> Python)
    dpor_mismatches: list[dict[str, Any]] = []
    for dp in data["dpor_cases"]:
        ga = ExecGraph.from_golden_dict(dp["graph_a"])
        gb = ExecGraph.from_golden_dict(dp["graph_b"])
        pa = eval_kat_graph_py(ga, ModelKind.TSO)
        ca = native.eval_kat_graph(ga, ModelKind.TSO)
        pb = eval_kat_graph_py(gb, ModelKind.TSO)
        cb = native.eval_kat_graph(gb, ModelKind.TSO)
        ok = (
            pa.sc_consistent == ca.sc_consistent == bool(dp["graph_a"]["sc_consistent"])
            and pb.sc_consistent == cb.sc_consistent == bool(dp["graph_b"]["sc_consistent"])
            and ((2, 3) in pa.fr_edges) == ((2, 3) in ca.fr_edges) == bool(dp["graph_a"]["fr_2_3"])
            and ((2, 3) in pb.fr_edges) == ((2, 3) in cb.fr_edges) == bool(dp["graph_b"]["fr_2_3"])
        )
        if not ok:
            dpor_mismatches.append({"name": dp["name"]})

    # 4. SB TSO fence-opt 4-case parity + Z3 optimal cost == 2
    fence_mismatches: list[dict[str, Any]] = []
    for fc in data["fence_opt_sb_tso"]:
        f1 = FenceKind.MFENCE if fc["f1"] else FenceKind.NONE
        f2 = FenceKind.MFENCE if fc["f2"] else FenceKind.NONE
        g = make_sb_graph(f1, f2)
        pr = eval_kat_graph_py(g, ModelKind.TSO)
        cr = native.eval_kat_graph(g, ModelKind.TSO)
        robust = pr.verdict == CheckVerdict.ROBUST
        if not (
            pr.weak_violation == cr.weak_violation == bool(fc["tso_weak_violation"])
            and robust == (cr.verdict == CheckVerdict.ROBUST) == bool(fc["robust"])
        ):
            fence_mismatches.append(fc)

    sb_syn = synthesize_minimal_fences_z3(
        make_sb_graph(),
        ModelKind.TSO,
        (
            RepairSlot("f1_mfence", 6, "fence", target_fence=FenceKind.MFENCE, cost=1),
            RepairSlot("f2_mfence", 7, "fence", target_fence=FenceKind.MFENCE, cost=1),
        ),
    )
    z3_sb_opt_ok = (
        sb_syn.status == "REPAIRED_OPTIMAL"
        and sb_syn.total_cost == 2
        and sb_syn.optimality_verified
    )

    # 5. Live compiled C++20 <atomic> litmus oracle
    litmus_report: dict[str, Any] | None = None
    litmus_ok = True
    if run_live_litmus:
        litmus_report = run_litmus_runner(iters=litmus_iters)
        litmus_ok = bool(litmus_report.get("all_sound_subset", False))

    all_pass = (
        sha_check["verified"]
        and len(kat_mismatches) == 0
        and len(dred_mismatches) == 0
        and len(dpor_mismatches) == 0
        and len(fence_mismatches) == 0
        and z3_sb_opt_ok
        and litmus_ok
    )
    return {
        "all_pass": all_pass,
        "sha256_check": sha_check,
        "kat_cases_checked": len(kat_cases),
        "kat_mismatches": kat_mismatches,
        "dred_cases_checked": len(dred_cases),
        "dred_mismatches": dred_mismatches,
        "dpor_cases_checked": len(data["dpor_cases"]),
        "dpor_mismatches": dpor_mismatches,
        "fence_opt_cases_checked": len(data["fence_opt_sb_tso"]),
        "fence_mismatches": fence_mismatches,
        "z3_sb_tso_min_cost_2_verified": z3_sb_opt_ok,
        "cpu_features": native.cpu_features(),
        "live_litmus": litmus_report,
    }
