"""CLI, zero-dependency MCP JSON-RPC 2.0 adapter, and 12/12 Cohort C red-team tests."""

from __future__ import annotations

import json

import pytest

from bench.cohort_c_redteam_12atk import run_cohort_c
from weakmemcert.cli import main as cli_main
from weakmemcert.mcp_adapter import WeakMemCertMCPServer


def test_cohort_c_all_12_redteam_attacks_blocked_shim_and_mcp() -> None:
    rep = run_cohort_c()
    assert rep["pass"] is True, f"Cohort C red-team failed: {rep}"
    assert rep["attacks_total"] == 12
    assert rep["attacks_blocked"] == 12
    for row in rep["attacks"]:
        assert row["blocked"] is True, f"Attack not blocked: {row}"
        assert str(row["shim_badge"]).startswith("FAIL_CLOSED:")
        assert str(row["mcp_badge"]).startswith("FAIL_CLOSED:")
        assert row["mcp_isError"] is True


def test_mcp_jsonrpc_handshake_and_positive_verification() -> None:
    srv = WeakMemCertMCPServer()

    init_resp = srv.handle_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert init_resp["result"]["serverInfo"]["name"] == "weakmemcert-mcp"

    ping_resp = srv.handle_request({"jsonrpc": "2.0", "id": 2, "method": "ping"})
    assert ping_resp["result"] == {}

    tools_resp = srv.handle_request({"jsonrpc": "2.0", "id": 3, "method": "tools/list"})
    tool_names = {t["name"] for t in tools_resp["result"]["tools"]}
    assert len(tool_names) == 7
    assert "weakmemcert_verify_robustness" in tool_names

    ok_resp = srv.handle_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "weakmemcert_verify_robustness",
                "arguments": {"preset": "sb_2fence", "model": "tso"},
            },
        }
    )
    assert ok_resp["result"]["isError"] is False
    assert ok_resp["result"]["structuredContent"]["accepted"] is True
    assert ok_resp["result"]["structuredContent"]["badge"] == "VERIFIED:SC_ROBUST"

    bad_method = srv.handle_request({"jsonrpc": "2.0", "id": 5, "method": "nonexistent/method"})
    assert bad_method["error"]["code"] == -32601


def test_cli_subcommands(capsys: pytest.CaptureFixture[str]) -> None:
    # 1. check: unfenced SB on TSO exits 2 (non-robust fail-closed); dual-fenced exits 0
    rc_bad = cli_main(["check", "--preset", "sb", "--model", "tso"])
    assert rc_bad == 2
    rc_ok = cli_main(["check", "--preset", "sb_2fence", "--model", "tso"])
    assert rc_ok == 0

    # 2. repair: single benchmark B01_SB_TSO
    rc_rep = cli_main(["repair", "--bench", "B01_SB_TSO"])
    assert rc_rep == 0

    # 3. dpor-ratio
    rc_dpor = cli_main(["dpor-ratio"])
    assert rc_dpor == 0

    # 4. cert-verify --skip-litmus
    rc_ver = cli_main(["cert-verify", "--skip-litmus"])
    assert rc_ver == 0

    # Ensure stdout contains valid JSON output from last subcommand
    captured = capsys.readouterr()
    last_json = captured.out[captured.out.rfind('{\n  "all_pass"'):]
    parsed = json.loads(last_json)
    assert parsed["all_pass"] is True
