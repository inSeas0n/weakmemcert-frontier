"""Standalone Z3 symbolic solver-law verification suite (`WM1`–`WM5b`, `BUG1`–`BUG5`)."""

from __future__ import annotations

import json
import os
import subprocess
import sys

from weakmemcert.native_bridge import repo_root


def test_z3_symbolic_proof_suite_passes_all_21_checks() -> None:
    root = repo_root()
    script = root / "proofs" / "symbolic" / "verify_weakmemcert_z3.py"
    assert script.is_file()
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    proc = subprocess.run(
        [sys.executable, str(script)],
        cwd=str(root),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Z3 suite failed:\n{proc.stdout}\n{proc.stderr}"
    data = json.loads(proc.stdout)
    assert data["all_pass"] is True
    assert data["total"] == 21
    assert data["passed"] == 21
    assert all(c["pass"] is True for c in data["checks"])
