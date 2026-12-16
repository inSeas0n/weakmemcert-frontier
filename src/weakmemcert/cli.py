"""WeakMemCert v1.0.0 — Command-Line Interface (`weakmemcert`).

Subcommands:
  - `check`: Verify SC-robustness of a preset or JSON execution graph under a KAT model.
  - `repair`: Synthesize provably minimum-cost fence/ordering repairs (single or all 24).
  - `dpor-ratio`: Quantify exact Mazurkiewicz vs (RF, CO) DPOR class reduction ratios.
  - `audit-source`: Strictly read-only Rust/C++20 atomic source SC-robustness audit.
  - `cert-verify`: Run full 4-way semantic-fidelity verification across Lean/C++/Python/Litmus.
  - `mcp-serve`: Start the zero-dependency MCP JSON-RPC 2.0 stdio server.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from weakmemcert.coarser_dpor import (
    analyze_coarser_dpor,
    build_standard_dpor_workloads,
)
from weakmemcert.ir import (
    ExecGraph,
    build_benchmark_suite_24,
)
from weakmemcert.mcp_adapter import WeakMemCertMCPServer, _graph_from_preset
from weakmemcert.shim import audit_rust_or_cpp_source, verify_robustness
from weakmemcert.source_extractor import (
    audit_source_text,
    downgrade_source_to_relaxed,
)
from weakmemcert.verify import verify_golden_vectors_4way
from weakmemcert.z3_synth import verify_benchmark_synthesis


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="weakmemcert",
        description="WeakMemCert v1.0.0 — Proof-Carrying KAT Weak-Memory Verifier & Synthesizer",
    )
    sub = p.add_subparsers(dest="command", required=True)

    p_chk = sub.add_parser("check", help="Check SC-robustness of a preset or JSON execution graph.")
    p_chk.add_argument(
        "--preset",
        default="sb",
        help="Preset: sb|sb_1fence|sb_2fence|mp_rlx|mp_ra|iriw_ra|lb",
    )
    p_chk.add_argument("--graph-json", type=Path, default=None, help="Path to ExecGraph JSON file.")
    p_chk.add_argument(
        "--model",
        default="tso",
        help="KAT model: tso|pso|ra|rc11|armv8_mca|ocaml|rlx_unsafe",
    )
    p_chk.add_argument("--no-native", action="store_true", help="Disable C++20/AVX-512F DLL check.")

    p_rep = sub.add_parser("repair", help="Synthesize exact minimum-cost fence/ordering repairs.")
    p_rep.add_argument("--bench", default="B01_SB_TSO", help="Benchmark ID (e.g. B01_SB_TSO).")
    p_rep.add_argument("--all-24", action="store_true", help="Run all 24 canonical benchmarks.")

    sub.add_parser("dpor-ratio", help="Compute exact Mazurkiewicz vs (RF, CO) DPOR ratios.")

    p_aud = sub.add_parser("audit-source", help="Read-only Rust/C++20 atomic source audit.")
    p_aud.add_argument("path", type=Path, help="Path to .rs or .cpp file (opened read-only).")
    p_aud.add_argument("--language", default=None, help="Override language: rust|cpp.")
    p_aud.add_argument(
        "--downgrade-relaxed",
        action="store_true",
        help="Also test in-memory synthetic Ordering::Relaxed downgrade (0 disk writes).",
    )

    p_ver = sub.add_parser(
        "cert-verify",
        help="Run 4-way golden-vector semantic-fidelity verifier.",
    )
    p_ver.add_argument(
        "--skip-litmus",
        action="store_true",
        help="Skip live C++20 <atomic> litmus run.",
    )
    p_ver.add_argument(
        "--litmus-iters",
        type=int,
        default=20_000,
        help="Litmus iterations per test.",
    )

    sub.add_parser("mcp-serve", help="Run the zero-dependency MCP JSON-RPC 2.0 stdio server.")
    return p


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    if args.command == "check":
        if args.graph_json is not None:
            raw = json.loads(args.graph_json.read_text(encoding="utf-8"))
            g = ExecGraph.from_golden_dict(raw)
        else:
            g = _graph_from_preset(args.preset)
        res = verify_robustness(g, args.model, use_native=not args.no_native)
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0 if res["accepted"] else 2

    if args.command == "repair":
        suite = build_benchmark_suite_24()
        if args.all_24:
            rows = [verify_benchmark_synthesis(b) for b in suite]
            all_ok = all(bool(r["pass"]) for r in rows)
            print(json.dumps({"total": len(rows), "all_pass": all_ok, "results": rows}, indent=2))
            return 0 if all_ok else 1
        by_id = {b.bench_id: b for b in suite}
        if args.bench not in by_id:
            print(f"Unknown benchmark ID: {args.bench}", file=sys.stderr)
            return 1
        row = verify_benchmark_synthesis(by_id[args.bench])
        print(json.dumps(row, indent=2))
        return 0 if bool(row["pass"]) else 1

    if args.command == "dpor-ratio":
        workloads = build_standard_dpor_workloads()
        reports = [analyze_coarser_dpor(w).__dict__ for w in workloads]
        print(json.dumps({"workloads": reports}, indent=2))
        return 0

    if args.command == "audit-source":
        path: Path = args.path
        if args.language:
            text = path.read_text(encoding="utf-8")
            res = audit_rust_or_cpp_source(text, language=args.language, source_name=path.name)
        else:
            res = audit_rust_or_cpp_source(path)
        payload: dict[str, object] = {"original": res}
        if args.downgrade_relaxed:
            raw_text = path.read_text(encoding="utf-8")
            lang = args.language or ("rust" if path.suffix.lower() == ".rs" else "cpp")
            dg_rep = audit_source_text(
                downgrade_source_to_relaxed(raw_text),
                language=lang,
                source_name=f"{path.name}#relaxed_downgrade",
            )
            payload["synthetic_relaxed_downgrade"] = {
                "all_models_robust": dg_rep.all_models_robust,
                "per_model": dg_rep.per_model,
            }
        print(json.dumps(payload, indent=2))
        return 0 if bool(res["accepted"]) else 2

    if args.command == "cert-verify":
        rep = verify_golden_vectors_4way(
            run_live_litmus=not args.skip_litmus,
            litmus_iters=args.litmus_iters,
        )
        print(json.dumps(rep, indent=2))
        return 0 if bool(rep["all_pass"]) else 1

    if args.command == "mcp-serve":
        WeakMemCertMCPServer().serve_stdio()
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
