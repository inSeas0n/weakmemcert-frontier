"""WeakMemCert v1.0.0 — Zero-Dependency MCP JSON-RPC 2.0 Tool Adapter.

Exposes WeakMemCert's fail-closed weak-memory verification, minimal-fence synthesis,
coarser-DPOR quotient guard, O(delta) DRed retraction audit, read-only Rust/C++ source
audit, and canonical SHA-256 certificate verification over standard MCP JSON-RPC 2.0.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

from weakmemcert.ir import (
    CustomKATModelSpec,
    ExecGraph,
    FenceKind,
    MemOrder,
    ModelKind,
    RepairSlot,
    make_iriw_graph,
    make_lb_graph,
    make_mp_graph,
    make_sb_graph,
)
from weakmemcert.shim import (
    audit_dpor_quotient,
    audit_dred_retraction,
    audit_rust_or_cpp_source,
    check_custom_kat_model,
    synthesize_minimal_fences,
    verify_cert_digest,
    verify_golden_bundle,
    verify_robustness,
)

MCP_PROTOCOL_VERSION = "2024-11-05"
SERVER_INFO = {"name": "weakmemcert-mcp", "version": "1.0.0"}

TOOL_SPECS: list[dict[str, Any]] = [
    {
        "name": "weakmemcert_verify_robustness",
        "description": (
            "Verify SC-robustness of an execution graph under a prefix-closed KAT memory "
            "model (TSO, PSO, RA, RC11, ARMv8-MCA, OCaml) with fail-closed badges."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "model": {"type": "string"},
                "graph": {"type": "object"},
                "preset": {"type": "string"},
                "use_native": {"type": "boolean"},
            },
            "required": ["model"],
        },
    },
    {
        "name": "weakmemcert_synthesize_fences",
        "description": (
            "Synthesize provably minimum-cost fence or atomic-ordering upgrades via Z3 "
            "Optimize CEGIS under WM5a monotonicity."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "model": {"type": "string"},
                "graph": {"type": "object"},
                "repair_slots": {"type": "array"},
            },
            "required": ["model", "graph", "repair_slots"],
        },
    },
    {
        "name": "weakmemcert_check_custom_model",
        "description": (
            "Audit whether a custom KAT memory model satisfies the structural "
            "prefix-closedness decidability guard (arXiv:2611.22663)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "name": {"type": "string"},
                "enforces_no_thin_air": {"type": "boolean"},
                "acyclic_axioms_only": {"type": "boolean"},
                "downward_closed_prefixes": {"type": "boolean"},
            },
            "required": [
                "name",
                "enforces_no_thin_air",
                "acyclic_axioms_only",
                "downward_closed_prefixes",
            ],
        },
    },
    {
        "name": "weakmemcert_audit_dpor_quotient",
        "description": (
            "Audit DPOR equivalence quotienting, accepting sound (RF, CO) classes and "
            "rejecting unsound RF-only over-coarsening (WM5b/BUG5)."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "model": {"type": "string"},
                "quotient_mode": {"type": "string"},
                "graphs": {"type": "array"},
            },
            "required": ["model", "quotient_mode", "graphs"],
        },
    },
    {
        "name": "weakmemcert_audit_source",
        "description": (
            "Read-only static audit of Rust std::sync::atomic or C++20 <atomic> code "
            "for weak-memory SC-robustness and minimal ordering repair."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "source": {"type": "string"},
                "file_path": {"type": "string"},
                "language": {"type": "string"},
                "models": {"type": "array"},
            },
        },
    },
    {
        "name": "weakmemcert_verify_certificate",
        "description": (
            "Verify a canonical RobustCert SHA-256 digest or golden_vectors.json bundle "
            "fail-closed against bit-flip tampering."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "mode": {"type": "string"},
                "model": {"type": "string"},
                "graph": {"type": "object"},
                "claimed_sha256": {"type": "string"},
                "golden_json_path": {"type": "string"},
                "golden_sha_path": {"type": "string"},
            },
        },
    },
    {
        "name": "weakmemcert_audit_dred_retraction",
        "description": (
            "Verify an O(delta) DRed incremental cycle retraction claim against exact "
            "full-TC & C++20/AVX-512F recomputation."
        ),
        "inputSchema": {
            "type": "object",
            "properties": {
                "num_events": {"type": "integer"},
                "base_edges": {"type": "array"},
                "del_edges": {"type": "array"},
                "claimed_has_cycle": {"type": "boolean"},
                "claimed_tc_edges": {"type": "array"},
            },
            "required": ["num_events", "base_edges", "del_edges", "claimed_has_cycle"],
        },
    },
]


def _graph_from_preset(preset: str) -> ExecGraph:
    key = preset.strip().lower()
    if key == "sb":
        return make_sb_graph()
    if key == "sb_1fence":
        return make_sb_graph(f1=FenceKind.MFENCE, f2=FenceKind.NONE)
    if key == "sb_2fence":
        return make_sb_graph(f1=FenceKind.MFENCE, f2=FenceKind.MFENCE)
    if key == "mp_rlx":
        return make_mp_graph(w_ord=MemOrder.RELAXED, r_ord=MemOrder.ACQUIRE)
    if key == "mp_ra":
        return make_mp_graph(w_ord=MemOrder.RELEASE, r_ord=MemOrder.ACQUIRE)
    if key == "iriw_ra":
        return make_iriw_graph(w_ord=MemOrder.RELEASE, r_ord=MemOrder.ACQUIRE)
    if key == "lb":
        return make_lb_graph()
    raise ValueError(f"Unknown preset graph: {preset!r}")


def _parse_repair_slots(raw_slots: list[dict[str, Any]]) -> tuple[RepairSlot, ...]:
    out: list[RepairSlot] = []
    for s in raw_slots:
        out.append(
            RepairSlot(
                slot_id=str(s["slot_id"]),
                event_id=int(s["event_id"]),
                upgrade_kind=str(s["upgrade_kind"]),
                target_fence=FenceKind.from_str(str(s.get("target_fence", "none"))),
                target_order=MemOrder.from_str(str(s.get("target_order", "relaxed"))),
                cost=int(s.get("cost", 1)),
            )
        )
    return tuple(out)


def graph_to_dict(g: ExecGraph) -> dict[str, Any]:
    """Serialize an `ExecGraph` into the canonical JSON object expected by MCP tools."""
    return {
        "name": g.name,
        "num_events": g.num_events,
        "events": [
            {
                "eid": e.eid,
                "tid": e.tid,
                "loc": e.loc,
                "kind": e.kind.to_str(),
                "order": e.order.to_str(),
                "fence_kind": e.fence_kind.to_str(),
            }
            for e in g.events
        ],
        "po": [[u, v] for u, v in g.po],
        "rf": [[u, v] for u, v in g.rf],
        "co": [[u, v] for u, v in g.co],
        "dep": [[u, v] for u, v in g.dep],
    }


class WeakMemCertMCPServer:
    """Zero-dependency JSON-RPC 2.0 MCP server dispatching fail-closed WeakMemCert tools."""

    def dispatch_tool(self, tool_name: str, arguments: dict[str, Any]) -> dict[str, Any]:
        if tool_name == "weakmemcert_verify_robustness":
            model = str(arguments["model"])
            use_native = bool(arguments.get("use_native", True))
            if "graph" in arguments and arguments["graph"] is not None:
                g = ExecGraph.from_golden_dict(arguments["graph"])
            elif "preset" in arguments and arguments["preset"] is not None:
                g = _graph_from_preset(str(arguments["preset"]))
            else:
                raise ValueError("Provide either 'graph' or 'preset'.")
            return verify_robustness(g, model, use_native=use_native)

        if tool_name == "weakmemcert_synthesize_fences":
            model = str(arguments["model"])
            g = ExecGraph.from_golden_dict(arguments["graph"])
            slots = _parse_repair_slots(arguments["repair_slots"])
            res = synthesize_minimal_fences(g, model, slots, use_native=True)
            res = dict(res)
            res["repaired_graph"] = graph_to_dict(res["repaired_graph"])
            return res

        if tool_name == "weakmemcert_check_custom_model":
            spec = CustomKATModelSpec(
                name=str(arguments["name"]),
                enforces_no_thin_air=bool(arguments["enforces_no_thin_air"]),
                acyclic_axioms_only=bool(arguments["acyclic_axioms_only"]),
                downward_closed_prefixes=bool(arguments["downward_closed_prefixes"]),
            )
            return check_custom_kat_model(spec)

        if tool_name == "weakmemcert_audit_dpor_quotient":
            model = str(arguments["model"])
            qmode = str(arguments["quotient_mode"])
            graphs = [ExecGraph.from_golden_dict(gd) for gd in arguments["graphs"]]
            return audit_dpor_quotient(graphs, model=model, quotient_mode=qmode)

        if tool_name == "weakmemcert_audit_source":
            lang = str(arguments.get("language", "rust"))
            raw_models = arguments.get("models")
            models = (
                tuple(ModelKind.from_str(str(m)) for m in raw_models)
                if raw_models
                else (ModelKind.TSO, ModelKind.RA, ModelKind.RC11, ModelKind.ARMV8_MCA)
            )
            if "file_path" in arguments and arguments["file_path"]:
                return audit_rust_or_cpp_source(
                    Path(str(arguments["file_path"])),
                    language=lang,
                    models=models,
                )
            if "source" in arguments and arguments["source"] is not None:
                return audit_rust_or_cpp_source(
                    str(arguments["source"]),
                    language=lang,
                    models=models,
                    source_name=str(arguments.get("source_name", "<mcp-snippet>")),
                )
            raise ValueError("Provide either 'source' or 'file_path'.")

        if tool_name == "weakmemcert_verify_certificate":
            mode = str(arguments.get("mode", "digest"))
            if mode == "golden_bundle":
                raw_jp = arguments.get("golden_json_path")
                raw_sp = arguments.get("golden_sha_path")
                jp = Path(str(raw_jp)) if raw_jp else None
                sp = Path(str(raw_sp)) if raw_sp else None
                return verify_golden_bundle(jp, sp)
            g = ExecGraph.from_golden_dict(arguments["graph"])
            model = str(arguments["model"])
            claimed = str(arguments["claimed_sha256"])
            return verify_cert_digest(g, model, claimed, use_native=True)

        if tool_name == "weakmemcert_audit_dred_retraction":
            n = int(arguments["num_events"])
            base_e = [(int(u), int(v)) for u, v in arguments["base_edges"]]
            del_e = [(int(u), int(v)) for u, v in arguments["del_edges"]]
            claimed_cyc = bool(arguments["claimed_has_cycle"])
            raw_tc = arguments.get("claimed_tc_edges")
            claimed_tc = [(int(u), int(v)) for u, v in raw_tc] if raw_tc is not None else None
            return audit_dred_retraction(
                n,
                base_e,
                del_e,
                claimed_has_cycle=claimed_cyc,
                claimed_tc_edges=claimed_tc,
                use_native=True,
            )

        raise KeyError(f"Unknown MCP tool: {tool_name!r}")

    def handle_request(self, req: dict[str, Any]) -> dict[str, Any]:
        req_id = req.get("id")
        method = str(req.get("method", ""))
        params = req.get("params") or {}

        if method == "initialize":
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": {"tools": {}},
                    "serverInfo": SERVER_INFO,
                },
            }
        if method == "ping":
            return {"jsonrpc": "2.0", "id": req_id, "result": {}}
        if method == "tools/list":
            return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": TOOL_SPECS}}
        if method == "tools/call":
            name = str(params.get("name", ""))
            args = params.get("arguments") or {}
            try:
                payload = self.dispatch_tool(name, args)
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "content": [{"type": "text", "text": json.dumps(payload, sort_keys=True)}],
                        "structuredContent": payload,
                        "isError": not bool(payload.get("accepted", True)),
                    },
                }
            except Exception as exc:
                err_payload = {
                    "accepted": False,
                    "status": "FAIL_CLOSED_EXCEPTION",
                    "badge": "FAIL_CLOSED:EXCEPTION",
                    "error": str(exc),
                }
                return {
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "content": [{"type": "text", "text": json.dumps(err_payload)}],
                        "structuredContent": err_payload,
                        "isError": True,
                    },
                }

        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32601, "message": f"Method not found: {method}"},
        }

    def serve_stdio(self) -> None:
        """Line-delimited JSON-RPC 2.0 stdio transport loop."""
        for line in sys.stdin:
            stripped = line.strip()
            if not stripped:
                continue
            try:
                req = json.loads(stripped)
            except json.JSONDecodeError as exc:
                resp = {
                    "jsonrpc": "2.0",
                    "id": None,
                    "error": {"code": -32700, "message": f"Parse error: {exc}"},
                }
            else:
                resp = self.handle_request(req)
            sys.stdout.write(json.dumps(resp) + "\n")
            sys.stdout.flush()
