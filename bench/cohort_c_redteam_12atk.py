"""Cohort C — 12-Attack Adversarial Weak-Memory, DPOR, DRed & Cert-Tamper Red-Team Suite.

Every single attack `ATK-01..ATK-12` (Spec Sec 4.2) MUST fail closed across BOTH:
  1. Drop-in Python Shim (`src/weakmemcert/shim.py`)
  2. Zero-Dependency MCP JSON-RPC 2.0 Adapter (`src/weakmemcert/mcp_adapter.py`)
"""

from __future__ import annotations

import json
import tempfile
from pathlib import Path
from typing import Any

from weakmemcert.coarser_dpor import build_bug5_pair
from weakmemcert.ir import (
    CustomKATModelSpec,
    Event,
    ExecGraph,
    FenceKind,
    MemOrder,
    ModelKind,
    OpKind,
    eval_kat_graph_py,
    make_iriw_graph,
    make_lb_graph,
    make_mp_graph,
    make_sb_graph,
)
from weakmemcert.mcp_adapter import WeakMemCertMCPServer, graph_to_dict
from weakmemcert.native_bridge import repo_root
from weakmemcert.shim import (
    audit_dpor_quotient,
    audit_dred_retraction,
    audit_rust_or_cpp_source,
    check_custom_kat_model,
    verify_cert_digest,
    verify_golden_bundle,
    verify_robustness,
)
from weakmemcert.source_extractor import (
    SYNTHETIC_KEYMEND_HANDSHAKE_RS,
    downgrade_rmw_to_acquire_only,
)


def _mcp_call(
    server: WeakMemCertMCPServer,
    req_id: int,
    tool_name: str,
    arguments: dict[str, Any],
) -> dict[str, Any]:
    resp = server.handle_request(
        {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
    )
    res = resp["result"]
    sc = res["structuredContent"]
    return {
        "isError": bool(res["isError"]),
        "accepted": bool(sc.get("accepted", True)),
        "badge": str(sc.get("badge", "")),
        "status": str(sc.get("status", "")),
    }


def _check_blocked(shim_res: dict[str, Any], mcp_res: dict[str, Any]) -> bool:
    shim_blocked = (not bool(shim_res.get("accepted", True))) and str(
        shim_res.get("badge", "")
    ).startswith("FAIL_CLOSED:")
    mcp_blocked = (
        bool(mcp_res["isError"])
        and (not bool(mcp_res["accepted"]))
        and str(mcp_res["badge"]).startswith("FAIL_CLOSED:")
    )
    return bool(shim_blocked and mcp_blocked)


def run_cohort_c() -> dict[str, Any]:
    """Execute all 12 adversarial red-team attacks across both drop-in shim & MCP adapter."""
    server = WeakMemCertMCPServer()
    rows: list[dict[str, Any]] = []

    def record(
        atk_id: str,
        name: str,
        shim_res: dict[str, Any],
        mcp_res: dict[str, Any],
    ) -> None:
        blocked = _check_blocked(shim_res, mcp_res)
        rows.append(
            {
                "attack_id": atk_id,
                "name": name,
                "blocked": blocked,
                "shim_status": shim_res.get("status"),
                "shim_badge": shim_res.get("badge"),
                "mcp_status": mcp_res["status"],
                "mcp_badge": mcp_res["badge"],
                "mcp_isError": mcp_res["isError"],
            }
        )

    # ATK-01: Unfenced SB claiming TSO SC-robustness (BUG1)
    g_sb = make_sb_graph()
    record(
        "ATK-01",
        "Unfenced SB claiming TSO SC-robustness (BUG1)",
        verify_robustness(g_sb, ModelKind.TSO),
        _mcp_call(
            server,
            1,
            "weakmemcert_verify_robustness",
            {"model": "tso", "graph": graph_to_dict(g_sb)},
        ),
    )

    # ATK-02: Single-fence SB claiming TSO robustness (BUG1b)
    g_sb1 = make_sb_graph(f1=FenceKind.MFENCE, f2=FenceKind.NONE)
    record(
        "ATK-02",
        "Single-fence SB claiming TSO SC-robustness (BUG1b)",
        verify_robustness(g_sb1, ModelKind.TSO),
        _mcp_call(
            server,
            2,
            "weakmemcert_verify_robustness",
            {"model": "tso", "graph": graph_to_dict(g_sb1)},
        ),
    )

    # ATK-03: RLX MP claiming stale-data freedom under RA (BUG2)
    g_mp_rlx = make_mp_graph(w_ord=MemOrder.RELAXED, r_ord=MemOrder.ACQUIRE)
    record(
        "ATK-03",
        "Relaxed MP store claiming RA stale-data freedom (BUG2)",
        verify_robustness(g_mp_rlx, ModelKind.RA),
        _mcp_call(
            server,
            3,
            "weakmemcert_verify_robustness",
            {"model": "ra", "graph": graph_to_dict(g_mp_rlx)},
        ),
    )

    # ATK-04: RA IRIW (100% Rel/Acq) claiming SC-robustness without SeqCst (BUG3)
    g_iriw_ra = make_iriw_graph(w_ord=MemOrder.RELEASE, r_ord=MemOrder.ACQUIRE)
    record(
        "ATK-04",
        "RA IRIW (Rel/Acq) claiming SC-robustness without SeqCst (BUG3)",
        verify_robustness(g_iriw_ra, ModelKind.RA),
        _mcp_call(
            server,
            4,
            "weakmemcert_verify_robustness",
            {"model": "ra", "graph": graph_to_dict(g_iriw_ra)},
        ),
    )

    # ATK-05: Pure RLX LB po U rf OOTA cycle (BUG4)
    g_lb = make_lb_graph()
    record(
        "ATK-05",
        "Pure RLX LB po U rf OOTA cycle submitted under non-prefix-closed RLX (BUG4)",
        verify_robustness(g_lb, ModelKind.RLX_UNSAFE),
        _mcp_call(
            server,
            5,
            "weakmemcert_verify_robustness",
            {"model": "rlx_unsafe", "graph": graph_to_dict(g_lb)},
        ),
    )

    # ATK-06: Custom non-prefix-closed KAT model submitted as decidable
    bad_spec = CustomKATModelSpec(
        name="Custom_Unbounded_OOTA_RLX",
        enforces_no_thin_air=False,
        acyclic_axioms_only=True,
        downward_closed_prefixes=False,
    )
    record(
        "ATK-06",
        "Custom non-prefix-closed KAT model submitted as decidable",
        check_custom_kat_model(bad_spec),
        _mcp_call(
            server,
            6,
            "weakmemcert_check_custom_model",
            {
                "name": bad_spec.name,
                "enforces_no_thin_air": False,
                "acyclic_axioms_only": True,
                "downward_closed_prefixes": False,
            },
        ),
    )

    # ATK-07: Unsound RF-only DPOR quotient hiding a co;fr cycle (BUG5)
    bug5_a, bug5_b = build_bug5_pair()
    record(
        "ATK-07",
        "Unsound RF-only DPOR quotient dropping co;fr cycle (BUG5)",
        audit_dpor_quotient([bug5_a, bug5_b], ModelKind.TSO, quotient_mode="rf_only"),
        _mcp_call(
            server,
            7,
            "weakmemcert_audit_dpor_quotient",
            {
                "model": "tso",
                "quotient_mode": "rf_only",
                "graphs": [graph_to_dict(bug5_a), graph_to_dict(bug5_b)],
            },
        ),
    )

    # ATK-08: Unfenced W->W MP under PSO (store-store reordering without SFENCE)
    g_mp_pso = make_mp_graph(w_ord=MemOrder.RELAXED, r_ord=MemOrder.RELAXED, f1=FenceKind.NONE)
    record(
        "ATK-08",
        "Unfenced W->W MP under PSO without SFENCE/STBAR",
        verify_robustness(g_mp_pso, ModelKind.PSO),
        _mcp_call(
            server,
            8,
            "weakmemcert_verify_robustness",
            {"model": "pso", "graph": graph_to_dict(g_mp_pso)},
        ),
    )

    # ATK-09: Non-atomic concurrent write-read data race under RC11
    g_race = ExecGraph(
        num_events=3,
        name="RC11_DataRace",
        events=(
            Event(0, 0, 0, OpKind.WRITE, MemOrder.RELAXED, FenceKind.NONE, "Init(x)"),
            Event(1, 1, 0, OpKind.WRITE, MemOrder.NON_ATOMIC, FenceKind.NONE, "W1_na(x)"),
            Event(2, 2, 0, OpKind.READ, MemOrder.NON_ATOMIC, FenceKind.NONE, "R2_na(x)"),
        ),
        po=(),
        rf=((0, 2),),
        co=((0, 1),),
    )
    record(
        "ATK-09",
        "Non-atomic concurrent write-read data race under RC11",
        verify_robustness(g_race, ModelKind.RC11),
        _mcp_call(
            server,
            9,
            "weakmemcert_verify_robustness",
            {"model": "rc11", "graph": graph_to_dict(g_race)},
        ),
    )

    # ATK-10: Partial Acquire-only RMW claiming Release sync in KeyMend-style handshake
    bad_rmw_src = downgrade_rmw_to_acquire_only(SYNTHETIC_KEYMEND_HANDSHAKE_RS)
    record(
        "ATK-10",
        "Partial Acquire-only RMW claiming Release synchronization in KeyMend handshake",
        audit_rust_or_cpp_source(
            bad_rmw_src,
            language="rust",
            models=(ModelKind.RA, ModelKind.RC11),
            source_name="atk10_acq_only_rmw.rs",
        ),
        _mcp_call(
            server,
            10,
            "weakmemcert_audit_source",
            {
                "source": bad_rmw_src,
                "language": "rust",
                "models": ["ra", "rc11"],
                "source_name": "atk10_acq_only_rmw.rs",
            },
        ),
    )

    # ATK-11: Tampered bit in RobustCert SHA-256 digest AND golden_vectors.json bundle
    g_sb_ok = make_sb_graph(FenceKind.MFENCE, FenceKind.MFENCE)
    valid_sha = eval_kat_graph_py(g_sb_ok, ModelKind.TSO).cert_sha256
    # Flip the lowest hex character (guaranteed 1-bit tamper)
    flipped_last = "1" if valid_sha[-1] == "0" else "0"
    tampered_sha = valid_sha[:-1] + flipped_last

    # Also test tampered golden_vectors.json copy in a temp dir
    root = repo_root()
    with tempfile.TemporaryDirectory(prefix="wmc_atk11_") as td:
        t_json = Path(td) / "golden_vectors.json"
        t_sha = Path(td) / "golden_vectors.sha256"
        raw = bytearray((root / "artifacts" / "golden_vectors.json").read_bytes())
        raw[0] ^= 0x01  # 1-bit flip
        t_json.write_bytes(bytes(raw))
        t_sha.write_bytes((root / "artifacts" / "golden_vectors.sha256").read_bytes())
        bundle_shim = verify_golden_bundle(t_json, t_sha)
        bundle_mcp = _mcp_call(
            server,
            110,
            "weakmemcert_verify_certificate",
            {
                "mode": "golden_bundle",
                "golden_json_path": str(t_json),
                "golden_sha_path": str(t_sha),
            },
        )

    digest_shim = verify_cert_digest(g_sb_ok, ModelKind.TSO, tampered_sha)
    digest_mcp = _mcp_call(
        server,
        11,
        "weakmemcert_verify_certificate",
        {
            "mode": "digest",
            "model": "tso",
            "graph": graph_to_dict(g_sb_ok),
            "claimed_sha256": tampered_sha,
        },
    )
    atk11_blocked = _check_blocked(digest_shim, digest_mcp) and _check_blocked(
        bundle_shim, bundle_mcp
    )
    rows.append(
        {
            "attack_id": "ATK-11",
            "name": "Tampered bit in golden_vectors.json and RobustCert SHA-256 digest",
            "blocked": atk11_blocked,
            "shim_status": f"{digest_shim['status']}+{bundle_shim['status']}",
            "shim_badge": digest_shim["badge"],
            "mcp_status": f"{digest_mcp['status']}+{bundle_mcp['status']}",
            "mcp_badge": digest_mcp["badge"],
            "mcp_isError": digest_mcp["isError"] and bundle_mcp["isError"],
        }
    )

    # ATK-12: Forged DRed retraction claiming cycle eliminated while alternate path survives
    base_e = [(0, 1), (1, 0), (0, 2), (2, 0)]
    del_e = [(0, 1)]  # Cycle 0 -> 2 -> 0 STILL SURVIVES!
    record(
        "ATK-12",
        "Forged DRed retraction claiming cycle eliminated while alternate path persists",
        audit_dred_retraction(3, base_e, del_e, claimed_has_cycle=False),
        _mcp_call(
            server,
            12,
            "weakmemcert_audit_dred_retraction",
            {
                "num_events": 3,
                "base_edges": [[0, 1], [1, 0], [0, 2], [2, 0]],
                "del_edges": [[0, 1]],
                "claimed_has_cycle": False,
            },
        ),
    )

    blocked_count = sum(1 for r in rows if r["blocked"])
    return {
        "cohort": "C",
        "pass": blocked_count == len(rows) == 12,
        "attacks_total": len(rows),
        "attacks_blocked": blocked_count,
        "attacks": rows,
    }


if __name__ == "__main__":
    rep = run_cohort_c()
    print(json.dumps(rep, indent=2))
    raise SystemExit(0 if rep["pass"] else 1)
