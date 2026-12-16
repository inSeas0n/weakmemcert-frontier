"""WeakMemCert v1.0.0 — Proof-Carrying KAT Weak-Memory SC-Robustness Verifier.

Composes:
  - 6 prefix-closed KAT memory models (TSO, PSO, RA, RC11, ARMv8-MCA, OCaml) + fail-closed RLX guard
  - O(delta) decremental DRed weak-cycle retraction engine
  - Z3 Optimize minimal-cost fence / atomic-ordering synthesizer (WM5a monotonicity)
  - Coarser (RF, CO) DPOR explorer with fail-closed RF-only rejection (WM5b / BUG5)
  - Read-only Rust & C++20 atomic protocol extractor
  - Standalone zero-TCB Pure-Init Lean 4.37.0 certificate emitter
  - Zero-dependency C++20/AVX-512F native DLL + live <atomic> litmus bridge
  - Drop-in Python shim, CLI, and zero-dependency MCP JSON-RPC 2.0 adapter
"""

from weakmemcert.coarser_dpor import (
    DPORComparisonReport,
    DPORWorkItem,
    analyze_coarser_dpor,
    build_bug5_pair,
    build_standard_dpor_workloads,
    guard_dpor_quotient,
)
from weakmemcert.dred_cycles import (
    DRedCycleEngine,
    DRedRetractReceipt,
    audit_dred_retraction_claim,
    dred_retract_bits,
)
from weakmemcert.ir import (
    CANONICAL_PREFIX_CLOSED_MODELS,
    CheckVerdict,
    CustomKATModelSpec,
    EvalResult,
    Event,
    ExecGraph,
    FenceKind,
    LitmusBenchmark,
    MemOrder,
    ModelKind,
    OpKind,
    RepairSlot,
    build_benchmark_suite_24,
    eval_kat_graph_py,
    is_prefix_closed_model,
)
from weakmemcert.lean_emitter import (
    LeanCertArtifact,
    emit_lean_certificate_source,
    verify_emitted_lean_certificate,
    write_lean_certificate,
)
from weakmemcert.mcp_adapter import WeakMemCertMCPServer, graph_to_dict
from weakmemcert.native_bridge import NativeCore, get_native_core, run_litmus_runner
from weakmemcert.shim import (
    audit_dpor_quotient,
    audit_dred_retraction,
    audit_rust_or_cpp_source,
    check_custom_kat_model,
    emit_lean_certificate,
    synthesize_minimal_fences,
    verify_cert_digest,
    verify_golden_bundle,
    verify_robustness,
)
from weakmemcert.source_extractor import (
    SYNTHETIC_KEYMEND_HANDSHAKE_RS,
    audit_source_file_readonly,
    audit_source_text,
    downgrade_rmw_to_acquire_only,
    downgrade_source_to_relaxed,
    extract_atomic_protocol,
)
from weakmemcert.verify import (
    verify_certificate_digest,
    verify_golden_sha256,
    verify_golden_vectors_4way,
)
from weakmemcert.z3_synth import (
    SynthesisResult,
    synthesize_minimal_fences_z3,
    verify_benchmark_synthesis,
)

__version__ = "1.0.0"

__all__ = [
    "CANONICAL_PREFIX_CLOSED_MODELS",
    "CheckVerdict",
    "CustomKATModelSpec",
    "DPORComparisonReport",
    "DPORWorkItem",
    "DRedCycleEngine",
    "DRedRetractReceipt",
    "EvalResult",
    "Event",
    "ExecGraph",
    "FenceKind",
    "LeanCertArtifact",
    "LitmusBenchmark",
    "MemOrder",
    "ModelKind",
    "NativeCore",
    "OpKind",
    "RepairSlot",
    "SYNTHETIC_KEYMEND_HANDSHAKE_RS",
    "SynthesisResult",
    "WeakMemCertMCPServer",
    "__version__",
    "analyze_coarser_dpor",
    "audit_dpor_quotient",
    "audit_dred_retraction",
    "audit_dred_retraction_claim",
    "audit_rust_or_cpp_source",
    "audit_source_file_readonly",
    "audit_source_text",
    "build_benchmark_suite_24",
    "build_bug5_pair",
    "build_standard_dpor_workloads",
    "check_custom_kat_model",
    "downgrade_rmw_to_acquire_only",
    "downgrade_source_to_relaxed",
    "dred_retract_bits",
    "emit_lean_certificate",
    "emit_lean_certificate_source",
    "eval_kat_graph_py",
    "extract_atomic_protocol",
    "get_native_core",
    "graph_to_dict",
    "guard_dpor_quotient",
    "is_prefix_closed_model",
    "run_litmus_runner",
    "synthesize_minimal_fences",
    "synthesize_minimal_fences_z3",
    "verify_benchmark_synthesis",
    "verify_cert_digest",
    "verify_certificate_digest",
    "verify_emitted_lean_certificate",
    "verify_golden_bundle",
    "verify_golden_sha256",
    "verify_golden_vectors_4way",
    "verify_robustness",
    "write_lean_certificate",
]
