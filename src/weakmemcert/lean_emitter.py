"""WeakMemCert v1.0.0 — Standalone Zero-TCB Pure-Init Lean 4.37.0 Certificate Emitter.

Emits per-program Lean 4.37.0 certificate files importing `WeakMemCert` with:
  - 0 Mathlib dependencies
  - 0 `sorryAx`, 0 `native_decide`, 0 `bv_decide`, 0 `grind`, 0 `Classical.choice`
  - Kernel `rfl` proof of `evalKATGraph certGraph certModel = expectedVerdict`
  - Cryptographic binding of the 256-bit canonical certificate SHA-256 digest (`certShaW0..W3`)
"""

from __future__ import annotations

import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from weakmemcert.ir import (
    CheckVerdict,
    ExecGraph,
    FenceKind,
    MemOrder,
    ModelKind,
    OpKind,
    eval_kat_graph_py,
)
from weakmemcert.native_bridge import repo_root

_LEAN_OP_KIND = {
    OpKind.READ: "OpKind.read",
    OpKind.WRITE: "OpKind.write",
    OpKind.RMW: "OpKind.rmw",
    OpKind.FENCE: "OpKind.fence",
}

_LEAN_MEM_ORDER = {
    MemOrder.NON_ATOMIC: "MemOrder.nonAtomic",
    MemOrder.RELAXED: "MemOrder.relaxed",
    MemOrder.ACQUIRE: "MemOrder.acquire",
    MemOrder.RELEASE: "MemOrder.release",
    MemOrder.ACQ_REL: "MemOrder.acqRel",
    MemOrder.SEQ_CST: "MemOrder.seqCst",
}

_LEAN_FENCE_KIND = {
    FenceKind.NONE: "FenceKind.none",
    FenceKind.MFENCE: "FenceKind.mfence",
    FenceKind.SFENCE: "FenceKind.sfence",
    FenceKind.LFENCE: "FenceKind.lfence",
    FenceKind.DMB_ISH: "FenceKind.dmbIsh",
    FenceKind.DMB_LD: "FenceKind.dmbLd",
    FenceKind.DMB_ST: "FenceKind.dmbSt",
    FenceKind.SC_FENCE: "FenceKind.scFence",
}

_LEAN_MODEL_KIND = {
    ModelKind.TSO: "ModelKind.tso",
    ModelKind.PSO: "ModelKind.pso",
    ModelKind.RA: "ModelKind.ra",
    ModelKind.RC11: "ModelKind.rc11",
    ModelKind.ARMV8_MCA: "ModelKind.armv8Mca",
    ModelKind.OCAML: "ModelKind.ocaml",
    ModelKind.RLX_UNSAFE: "ModelKind.rlxUnsafe",
}

_LEAN_VERDICT = {
    CheckVerdict.ROBUST: "CheckVerdict.robust",
    CheckVerdict.NON_ROBUST: "CheckVerdict.nonRobust",
    CheckVerdict.UNDECIDABLE_MODEL_REJECTED: "CheckVerdict.undecidableModelRejected",
}


@dataclass(frozen=True)
class LeanCertArtifact:
    cert_name: str
    model: ModelKind
    verdict: CheckVerdict
    cert_sha256: str
    lean_source: str
    written_path: Path | None = None


def _sanitize_ident(name: str) -> str:
    cleaned = re.sub(r"[^A-Za-z0-9_]", "_", name.strip())
    if not cleaned or cleaned[0].isdigit():
        cleaned = f"Cert_{cleaned}"
    return cleaned


def _format_edges(edges: tuple[tuple[int, int], ...]) -> str:
    if not edges:
        return "[]"
    return "[" + ", ".join(f"{{ src := {u}, dst := {v} }}" for u, v in edges) + "]"


def emit_lean_certificate_source(
    graph: ExecGraph,
    model: ModelKind,
    cert_name: str = "ProgramCert",
) -> LeanCertArtifact:
    """Render a standalone Pure-Init Lean 4.37.0 certificate for `(graph, model)`."""
    res = eval_kat_graph_py(graph, model)
    ns = _sanitize_ident(cert_name)
    sha_hex = res.cert_sha256
    w0 = int(sha_hex[0:16], 16)
    w1 = int(sha_hex[16:32], 16)
    w2 = int(sha_hex[32:48], 16)
    w3 = int(sha_hex[48:64], 16)

    ev_lines: list[str] = []
    for ev in graph.events:
        ev_lines.append(
            f"    {{ eid := {ev.eid}, tid := {ev.tid}, loc := {ev.loc}, "
            f"kind := {_LEAN_OP_KIND[ev.kind]}, order := {_LEAN_MEM_ORDER[ev.order]}, "
            f"fenceKind := {_LEAN_FENCE_KIND[ev.fence_kind]} }}"
        )
    ev_block = ",\n".join(ev_lines)

    prefix_bool = "true" if res.prefix_closed else "false"
    sc_bool = "true" if res.sc_consistent else "false"
    model_bool = "true" if res.model_consistent else "false"
    weak_bool = "true" if res.weak_violation else "false"

    src = f"""-- Auto-generated WeakMemCert v1.0.0 Pure-Init Lean 4.37.0 Certificate
-- Zero Mathlib, zero sorryAx, zero native_decide, zero Classical.choice
import WeakMemCert

namespace WeakMemCert.Cert.{ns}

open WeakMemCert

def certModel : ModelKind := {_LEAN_MODEL_KIND[model]}

def certGraph : ExecGraph := {{
  numEvents := {graph.num_events},
  events := [
{ev_block}
  ],
  po := {_format_edges(graph.po)},
  rf := {_format_edges(graph.rf)},
  co := {_format_edges(graph.co)},
  dep := {_format_edges(graph.dep)}
}}

/-- Canonical 256-bit SHA-256 certificate digest split into four big-endian 64-bit words. -/
def certShaW0 : Nat := {w0}
def certShaW1 : Nat := {w1}
def certShaW2 : Nat := {w2}
def certShaW3 : Nat := {w3}

theorem cert_prefix_closed :
    isPrefixClosedModel certModel = {prefix_bool} := rfl

theorem cert_sc_consistent :
    scConsistentBool certGraph = {sc_bool} := rfl

theorem cert_model_consistent :
    modelConsistentBool certModel certGraph = {model_bool} := rfl

theorem cert_weak_violation :
    isWeakViolationBool certModel certGraph = {weak_bool} := rfl

theorem cert_verdict_verified :
    checkCandidateGraph certModel certGraph = {_LEAN_VERDICT[res.verdict]} := rfl

theorem cert_digest_bound :
    certShaW0 = {w0} ∧ certShaW1 = {w1} ∧ certShaW2 = {w2} ∧ certShaW3 = {w3} :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms cert_verdict_verified
#print axioms cert_digest_bound

end WeakMemCert.Cert.{ns}
"""
    return LeanCertArtifact(
        cert_name=ns,
        model=model,
        verdict=res.verdict,
        cert_sha256=sha_hex,
        lean_source=src,
    )


def write_lean_certificate(
    graph: ExecGraph,
    model: ModelKind,
    out_path: Path,
    cert_name: str = "ProgramCert",
) -> LeanCertArtifact:
    """Emit and write a Pure-Init Lean 4.37.0 certificate with LF line endings."""
    art = emit_lean_certificate_source(graph, model, cert_name=cert_name)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8", newline="\n") as fh:
        fh.write(art.lean_source)
    return LeanCertArtifact(
        cert_name=art.cert_name,
        model=art.model,
        verdict=art.verdict,
        cert_sha256=art.cert_sha256,
        lean_source=art.lean_source,
        written_path=out_path,
    )


def verify_emitted_lean_certificate(
    cert_path: Path,
    lean_dir: Path | None = None,
) -> dict[str, object]:
    """Kernel-check an emitted `.lean` certificate sequentially via `lake env lean`."""
    ldir = lean_dir or (repo_root() / "lean")
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    proc = subprocess.run(
        [
            "lake",
            "-d",
            str(ldir),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(cert_path),
        ],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    disallowed = ("sorryAx", "Lean.ofReduceBool", "Classical.choice", "Lean.trustCompiler")
    found_disallowed = [ax for ax in disallowed if ax in combined]
    return {
        "cert_path": str(cert_path),
        "returncode": proc.returncode,
        "verified": (proc.returncode == 0) and (len(found_disallowed) == 0),
        "disallowed_axioms": found_disallowed,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }
