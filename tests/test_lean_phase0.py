"""Phase-0 Pure-Init Lean 4.37.0 proof tower, axiom audit, golden-vector & negative-control tests.

Strictly sequential (`concurrency: 1`) so `VerifyAxioms.lean` never reads stale `.olean` files.
"""

from __future__ import annotations

import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

from weakmemcert.ir import FenceKind, ModelKind, make_sb_graph
from weakmemcert.lean_emitter import verify_emitted_lean_certificate, write_lean_certificate
from weakmemcert.native_bridge import repo_root


def _cpu_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_build_verify_axioms_and_golden_vectors() -> None:
    """Verify lake build, 62/62 VerifyAxioms (0 disallowed, 0 Classical.choice), and golden SHA."""
    root = repo_root()
    lean_dir = root / "lean"
    env = _cpu_env()

    # 1. Clean build with strict flags (configured in lakefile.toml)
    p_build = subprocess.run(
        ["lake", "-d", str(lean_dir), "build", "WeakMemCert"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_build.returncode == 0, f"lake build failed:\n{p_build.stdout}\n{p_build.stderr}"

    # 2. Axiom audit via VerifyAxioms.lean
    p_ax = subprocess.run(
        [
            "lake",
            "-d",
            str(lean_dir),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            str(lean_dir / "VerifyAxioms.lean"),
        ],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_ax.returncode == 0, f"VerifyAxioms failed:\n{p_ax.stdout}\n{p_ax.stderr}"
    combined = p_ax.stdout + "\n" + p_ax.stderr
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "Classical.choice"):
        assert forbidden not in combined, f"Forbidden axiom {forbidden} found in VerifyAxioms!"
    theorem_lines = [
        ln
        for ln in p_ax.stdout.splitlines()
        if "does not depend on any axioms" in ln or "depends on axioms:" in ln
    ]
    assert len(theorem_lines) >= 60, f"Expected >= 60 audited theorems, got {len(theorem_lines)}"

    # 3. Deterministic golden-vector emission & SHA-256 parity
    p_emit = subprocess.run(
        [
            "lake",
            "-d",
            str(lean_dir),
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            str(lean_dir / "EmitGoldenVectors.lean"),
        ],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert p_emit.returncode == 0, f"EmitGoldenVectors failed:\n{p_emit.stdout}\n{p_emit.stderr}"

    raw_json = (root / "artifacts" / "golden_vectors.json").read_bytes()
    assert b"\r\n" not in raw_json, "golden_vectors.json must use LF line endings"
    py_sha = hashlib.sha256(raw_json).hexdigest()
    recorded_sha = (
        (root / "artifacts" / "golden_vectors.sha256")
        .read_text(encoding="utf-8")
        .strip()
        .split()[0]
    )
    assert py_sha == recorded_sha


def test_ten_failing_negative_controls_strict_kernel_elaboration() -> None:
    """All 10/10 lean/neg/*.lean files MUST fail strictly on kernel elaboration (rc = 1)."""
    root = repo_root()
    lean_dir = root / "lean"
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    assert len(neg_files) == 10, f"Expected 10 negative controls, found {len(neg_files)}"

    env = _cpu_env()
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "-d",
                str(lean_dir),
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        out = proc.stdout + "\n" + proc.stderr
        assert proc.returncode == 1, f"{nf.name} unexpectedly succeeded (rc={proc.returncode})!"
        assert "unknown module" not in out.lower(), f"{nf.name} failed on missing import:\n{out}"
        assert "failed to reduce" not in out.lower(), f"{nf.name} got stuck instead of falsified!"
        assert (
            "proved that the proposition" in out
            or "type mismatch" in out
            or "is not definitionally equal" in out
        ), f"{nf.name} failed for unexpected reason:\n{out}"


def test_emitted_standalone_lean_certificate_verifies_zero_axioms() -> None:
    """Emitted per-program Lean 4.37.0 certificate passes kernel check with 0 disallowed axioms."""
    g = make_sb_graph(FenceKind.MFENCE, FenceKind.MFENCE)
    with tempfile.TemporaryDirectory(prefix="wmc_pytest_cert_") as td:
        out_p = Path(td) / "SB_DualFence_Cert.lean"
        art = write_lean_certificate(g, ModelKind.TSO, out_p, cert_name="SB_DualFence_Pytest")
        assert art.verdict.to_str() == "ROBUST"
        res = verify_emitted_lean_certificate(out_p)
        assert res["verified"] is True, f"Certificate check failed: {res}"
        assert res["disallowed_axioms"] == []
