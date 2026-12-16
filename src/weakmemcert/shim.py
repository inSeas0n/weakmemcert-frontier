"""WeakMemCert v1.0.0 — Fail-Closed Drop-In Python Verification & Synthesis Shim.

Public drop-in API (`Law 5A1` Betamax avoidance):
  - `verify_robustness`
  - `synthesize_minimal_fences`
  - `audit_rust_or_cpp_source`
  - `emit_lean_certificate`
  - `check_custom_kat_model`
  - `audit_dpor_quotient`
  - `audit_dred_retraction`
  - `verify_cert_digest`
  - `verify_golden_bundle`
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from weakmemcert.coarser_dpor import guard_dpor_quotient
from weakmemcert.dred_cycles import audit_dred_retraction_claim
from weakmemcert.ir import (
    CheckVerdict,
    CustomKATModelSpec,
    ExecGraph,
    ModelKind,
    RepairSlot,
    edges_to_bitrows,
    eval_kat_graph_py,
    tc_bits,
)
from weakmemcert.lean_emitter import (
    emit_lean_certificate_source,
    verify_emitted_lean_certificate,
    write_lean_certificate,
)
from weakmemcert.native_bridge import get_native_core
from weakmemcert.source_extractor import (
    audit_source_file_readonly,
    audit_source_text,
)
from weakmemcert.verify import verify_certificate_digest, verify_golden_sha256
from weakmemcert.z3_synth import synthesize_minimal_fences_z3


def verify_robustness(
    graph: ExecGraph,
    model: ModelKind | str,
    use_native: bool = True,
) -> dict[str, Any]:
    """Fail-closed SC-robustness check with optional C++20/AVX-512F differential parity."""
    m = ModelKind.from_str(model) if isinstance(model, str) else model
    py_res = eval_kat_graph_py(graph, m)

    native_parity = True
    if use_native:
        cpp_res = get_native_core().eval_kat_graph(graph, m)
        native_parity = (
            py_res.prefix_closed == cpp_res.prefix_closed
            and py_res.sc_consistent == cpp_res.sc_consistent
            and py_res.model_consistent == cpp_res.model_consistent
            and py_res.weak_violation == cpp_res.weak_violation
            and py_res.has_data_race == cpp_res.has_data_race
            and py_res.verdict == cpp_res.verdict
            and py_res.fr_edges == cpp_res.fr_edges
            and py_res.cert_sha256 == cpp_res.cert_sha256
        )
        if not native_parity:
            return {
                "accepted": False,
                "status": "INTERNAL_NATIVE_PARITY_MISMATCH",
                "badge": "FAIL_CLOSED:PARITY_MISMATCH",
                "model": m.to_str(),
                "native_parity": False,
            }

    if not py_res.prefix_closed:
        return {
            "accepted": False,
            "status": "UNDECIDABLE_MODEL_REJECTED",
            "badge": "FAIL_CLOSED:UNDECIDABLE_MODEL",
            "model": m.to_str(),
            "verdict": py_res.verdict.to_str(),
            "prefix_closed": False,
            "sc_consistent": py_res.sc_consistent,
            "model_consistent": py_res.model_consistent,
            "weak_violation": py_res.weak_violation,
            "has_data_race": py_res.has_data_race,
            "fr_edges": [list(e) for e in py_res.fr_edges],
            "cert_sha256": py_res.cert_sha256,
            "native_parity": native_parity,
        }

    if py_res.has_data_race:
        return {
            "accepted": False,
            "status": "DATA_RACE_UB_REJECTED",
            "badge": "FAIL_CLOSED:RC11_DATA_RACE_UB",
            "model": m.to_str(),
            "verdict": "DATA_RACE_UB_REJECTED",
            "prefix_closed": True,
            "sc_consistent": py_res.sc_consistent,
            "model_consistent": py_res.model_consistent,
            "weak_violation": py_res.weak_violation,
            "has_data_race": True,
            "fr_edges": [list(e) for e in py_res.fr_edges],
            "cert_sha256": py_res.cert_sha256,
            "native_parity": native_parity,
        }

    if py_res.verdict != CheckVerdict.ROBUST:
        return {
            "accepted": False,
            "status": "NON_ROBUST_COUNTEREXAMPLE",
            "badge": "FAIL_CLOSED:NON_ROBUST",
            "model": m.to_str(),
            "verdict": py_res.verdict.to_str(),
            "prefix_closed": True,
            "sc_consistent": py_res.sc_consistent,
            "model_consistent": py_res.model_consistent,
            "weak_violation": py_res.weak_violation,
            "has_data_race": False,
            "fr_edges": [list(e) for e in py_res.fr_edges],
            "cert_sha256": py_res.cert_sha256,
            "native_parity": native_parity,
        }

    return {
        "accepted": True,
        "status": "ROBUST_CERTIFIED",
        "badge": "VERIFIED:SC_ROBUST",
        "model": m.to_str(),
        "verdict": py_res.verdict.to_str(),
        "prefix_closed": True,
        "sc_consistent": py_res.sc_consistent,
        "model_consistent": py_res.model_consistent,
        "weak_violation": py_res.weak_violation,
        "has_data_race": False,
        "fr_edges": [list(e) for e in py_res.fr_edges],
        "cert_sha256": py_res.cert_sha256,
        "native_parity": native_parity,
    }


def check_custom_kat_model(spec: CustomKATModelSpec) -> dict[str, Any]:
    """Fail-closed structural KAT prefix-closedness guard (`arXiv:2611.22663`, `ATK-06`)."""
    if spec.is_prefix_closed():
        return {
            "accepted": True,
            "status": "PREFIX_CLOSED_DECIDABLE",
            "badge": "VERIFIED:PREFIX_CLOSED_KAT",
            "model_name": spec.name,
        }
    return {
        "accepted": False,
        "status": "UNDECIDABLE_MODEL_REJECTED",
        "badge": "FAIL_CLOSED:NON_PREFIX_CLOSED",
        "model_name": spec.name,
        "reason": (
            "Model violates KAT prefix-closedness / no-thin-air decidability boundary "
            "(arXiv:2611.22663)."
        ),
    }


def synthesize_minimal_fences(
    graph: ExecGraph,
    model: ModelKind | str,
    repair_slots: tuple[RepairSlot, ...],
    use_native: bool = True,
) -> dict[str, Any]:
    """Synthesize a provably minimum-cost fence/ordering repair and cross-verify via AVX-512F."""
    m = ModelKind.from_str(model) if isinstance(model, str) else model
    syn = synthesize_minimal_fences_z3(graph, m, repair_slots)
    accepted = syn.status in ("ALREADY_ROBUST", "REPAIRED_OPTIMAL")

    native_verified = True
    if accepted and use_native:
        cpp_res = get_native_core().eval_kat_graph(syn.repaired_graph, m)
        native_verified = (
            cpp_res.verdict == CheckVerdict.ROBUST
            and (not cpp_res.has_data_race)
            and cpp_res.cert_sha256 == syn.cert_sha256
        )
        if not native_verified:
            accepted = False

    badge = (
        f"VERIFIED:{syn.status}"
        if accepted
        else f"FAIL_CLOSED:{syn.status}"
    )
    return {
        "accepted": accepted,
        "status": syn.status,
        "badge": badge,
        "model": m.to_str(),
        "initial_verdict": syn.initial_verdict.to_str(),
        "repaired_verdict": syn.repaired_verdict.to_str(),
        "selected_slots": [s.slot_id for s in syn.selected_slots],
        "total_cost": syn.total_cost,
        "optimality_verified": syn.optimality_verified,
        "explored_candidates": syn.explored_candidates,
        "cert_sha256": syn.cert_sha256,
        "native_verified": native_verified,
        "repaired_graph": syn.repaired_graph,
    }


def audit_rust_or_cpp_source(
    source_or_path: str | Path,
    language: str = "rust",
    models: tuple[ModelKind, ...] = (
        ModelKind.TSO,
        ModelKind.RA,
        ModelKind.RC11,
        ModelKind.ARMV8_MCA,
    ),
    source_name: str = "<snippet>",
) -> dict[str, Any]:
    """Read-only static audit of Rust (`std::sync::atomic`) or C++20 (`<atomic>`) source."""
    if isinstance(source_or_path, Path):
        rep, _ = audit_source_file_readonly(source_or_path, language=None, models=models)
    else:
        rep = audit_source_text(
            source_or_path,
            language=language,
            models=models,
            source_name=source_name,
        )

    accepted = rep.all_models_robust and (not rep.has_non_atomic_shared_access)
    if rep.has_non_atomic_shared_access:
        status = "DATA_RACE_UB_REJECTED"
        badge = "FAIL_CLOSED:NON_ATOMIC_RACE"
    elif accepted:
        status = "SOURCE_ROBUST_CERTIFIED"
        badge = "VERIFIED:SOURCE_SC_ROBUST"
    else:
        status = "SOURCE_NON_ROBUST_REPAIR_REQUIRED"
        badge = "FAIL_CLOSED:SOURCE_NON_ROBUST"

    return {
        "accepted": accepted,
        "status": status,
        "badge": badge,
        "source_name": rep.source_name,
        "language": rep.language,
        "source_sha256": rep.source_sha256,
        "protocol_pattern": rep.protocol_pattern,
        "symbols": list(rep.symbols),
        "operation_count": rep.operation_count,
        "has_non_atomic_shared_access": rep.has_non_atomic_shared_access,
        "all_models_robust": rep.all_models_robust,
        "per_model": rep.per_model,
    }


def emit_lean_certificate(
    graph: ExecGraph,
    model: ModelKind | str,
    out_path: Path | None = None,
    cert_name: str = "ProgramCert",
    verify_with_lake: bool = False,
) -> dict[str, Any]:
    """Emit (and optionally kernel-verify via Lean 4.37.0) a standalone zero-TCB certificate."""
    m = ModelKind.from_str(model) if isinstance(model, str) else model
    if out_path is not None:
        art = write_lean_certificate(graph, m, out_path, cert_name=cert_name)
    else:
        art = emit_lean_certificate_source(graph, m, cert_name=cert_name)

    verification: dict[str, object] | None = None
    if verify_with_lake:
        if out_path is None:
            raise ValueError("verify_with_lake=True requires out_path to be set.")
        verification = verify_emitted_lean_certificate(out_path)

    return {
        "cert_name": art.cert_name,
        "model": m.to_str(),
        "verdict": art.verdict.to_str(),
        "cert_sha256": art.cert_sha256,
        "written_path": str(art.written_path) if art.written_path is not None else None,
        "lean_source": art.lean_source,
        "lake_verification": verification,
    }


def audit_dpor_quotient(
    graphs: list[ExecGraph],
    model: ModelKind | str = ModelKind.TSO,
    quotient_mode: str = "rf_co",
) -> dict[str, Any]:
    """Fail-closed DPOR quotient guard rejecting unsound `rf_only` over-coarsening (`ATK-07`)."""
    m = ModelKind.from_str(model) if isinstance(model, str) else model
    res = guard_dpor_quotient(graphs, m, quotient_mode=quotient_mode)
    accepted = bool(res["accepted"])
    res["badge"] = (
        "VERIFIED:SOUND_DPOR_QUOTIENT" if accepted else f"FAIL_CLOSED:{res['status']}"
    )
    return res


def audit_dred_retraction(
    num_events: int,
    base_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    del_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]],
    claimed_has_cycle: bool,
    claimed_tc_edges: tuple[tuple[int, int], ...] | list[tuple[int, int]] | None = None,
    use_native: bool = True,
) -> dict[str, Any]:
    """Fail-closed verifier catching forged `DRed` retractions (`ATK-12`) with AVX-512F parity."""
    ok, reason = audit_dred_retraction_claim(
        num_events,
        base_edges,
        del_edges,
        claimed_has_cycle=claimed_has_cycle,
        claimed_tc_edges=claimed_tc_edges,
    )
    native_cycle: bool | None = None
    if use_native:
        base_r = edges_to_bitrows(num_events, base_edges)
        old_tc = tc_bits(base_r, num_events)
        del_r = edges_to_bitrows(num_events, del_edges)
        cpp_tc = get_native_core().dred_retract_bitset64(base_r, old_tc, del_r, num_events)
        native_cycle = any((cpp_tc[i] >> i) & 1 for i in range(num_events))
        if claimed_has_cycle != native_cycle:
            ok = False
    return {
        "accepted": ok,
        "status": reason,
        "badge": "VERIFIED:DRED_RETRACTION" if ok else "FAIL_CLOSED:FORGED_DRED_RETRACTION",
        "native_surviving_cycle": native_cycle,
    }


def verify_cert_digest(
    graph: ExecGraph,
    model: ModelKind | str,
    claimed_sha256: str,
    use_native: bool = True,
) -> dict[str, Any]:
    """Fail-closed verification of a `RobustCert` canonical SHA-256 digest (`ATK-11`)."""
    m = ModelKind.from_str(model) if isinstance(model, str) else model
    res = verify_certificate_digest(graph, m, claimed_sha256, use_native=use_native)
    ok = bool(res["verified"])
    res["accepted"] = ok
    res["badge"] = "VERIFIED:CERT_DIGEST" if ok else "FAIL_CLOSED:TAMPERED_CERT_DIGEST"
    return res


def verify_golden_bundle(
    golden_json_path: Path | None = None,
    golden_sha_path: Path | None = None,
) -> dict[str, Any]:
    """Fail-closed SHA-256 verification of `artifacts/golden_vectors.json` (`ATK-11`)."""
    res = verify_golden_sha256(golden_json_path, golden_sha_path)
    ok = bool(res["verified"])
    res["accepted"] = ok
    res["badge"] = "VERIFIED:GOLDEN_BUNDLE" if ok else "FAIL_CLOSED:TAMPERED_GOLDEN_BUNDLE"
    return res
