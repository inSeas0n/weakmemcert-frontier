"""Coarser-DPOR quotienting, BUG5 refutation, and read-only Rust/C++20 source audit tests."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path

from weakmemcert.coarser_dpor import (
    analyze_coarser_dpor,
    build_bug5_pair,
    build_standard_dpor_workloads,
    guard_dpor_quotient,
    verify_rf_co_exactness_exhaustive,
)
from weakmemcert.ir import ModelKind
from weakmemcert.shim import audit_rust_or_cpp_source
from weakmemcert.source_extractor import (
    SYNTHETIC_KEYMEND_HANDSHAKE_RS,
    audit_source_file_readonly,
    audit_source_text,
    downgrade_rmw_to_acquire_only,
    downgrade_source_to_relaxed,
)


def test_coarser_dpor_ratios_and_wm5b_soundness() -> None:
    workloads = build_standard_dpor_workloads()
    reports = [analyze_coarser_dpor(w) for w in workloads]
    by_name = {r.program_name: r for r in reports}

    assert all(r.missed_violations_rf_co == 0 for r in reports)
    assert by_name["W3_R1_SameLoc"].rf_co_vs_mazurkiewicz_ratio > 1.8
    assert by_name["W4_R1_Overwrite"].rf_co_vs_mazurkiewicz_ratio > 3.6
    assert by_name["W5_R1_Overwrite"].rf_co_vs_mazurkiewicz_ratio > 8.8
    assert by_name["W4_R1_Overwrite"].rf_only_rejected_fail_closed is True
    assert verify_rf_co_exactness_exhaustive(num_writes=3) is True


def test_bug5_rf_only_rejected_while_rf_co_accepted() -> None:
    ga, gb = build_bug5_pair()
    r_bad = guard_dpor_quotient([ga, gb], ModelKind.TSO, quotient_mode="rf_only")
    assert r_bad["accepted"] is False
    assert r_bad["status"] == "REJECTED_UNSOUND_RF_ONLY_QUOTIENT"
    assert r_bad["bug5_conflicts_detected"] >= 1

    r_good = guard_dpor_quotient([ga, gb], ModelKind.TSO, quotient_mode="rf_co")
    assert r_good["accepted"] is True
    assert r_good["quotient_classes"] == 2


def test_rust_keymend_handshake_and_downgrades() -> None:
    # 1. Clean AcqRel/Release/Acquire handshake is SC-robust across all 4 models
    ok_res = audit_rust_or_cpp_source(
        SYNTHETIC_KEYMEND_HANDSHAKE_RS,
        language="rust",
        source_name="synthetic_inject.rs",
    )
    assert ok_res["accepted"] is True
    assert ok_res["all_models_robust"] is True
    assert "CLIPBOARD_RESTORE_GEN" in ok_res["symbols"]
    assert "LAST_KEYMEND_CLIP_SEQ" in ok_res["symbols"]

    # 2. Synthetic Relaxed downgrade fails closed with minimal repair synthesized
    dg = downgrade_source_to_relaxed(SYNTHETIC_KEYMEND_HANDSHAKE_RS)
    dg_res = audit_rust_or_cpp_source(dg, language="rust", source_name="downgraded.rs")
    assert dg_res["accepted"] is False
    assert dg_res["per_model"]["ra"]["robust"] is False
    assert dg_res["per_model"]["ra"]["synthesis_status"] == "REPAIRED_OPTIMAL"
    assert dg_res["per_model"]["rc11"]["robust"] is False

    # 3. ATK-10 Acquire-only RMW fails closed on RA/RC11
    acq_only = downgrade_rmw_to_acquire_only(SYNTHETIC_KEYMEND_HANDSHAKE_RS)
    acq_res = audit_rust_or_cpp_source(
        acq_only,
        language="rust",
        models=(ModelKind.RA, ModelKind.RC11),
        source_name="acq_only.rs",
    )
    assert acq_res["accepted"] is False


def test_cpp20_atomic_and_non_atomic_race_detection() -> None:
    cpp_good = """
    #include <atomic>
    std::atomic<int> data{0};
    std::atomic<int> flag{0};
    void prod() {
        data.store(42, std::memory_order_relaxed);
        flag.store(1, std::memory_order_release);
    }
    int cons() {
        if (flag.load(std::memory_order_acquire))
            return data.load(std::memory_order_relaxed);
        return 0;
    }
    """
    rep_good = audit_source_text(cpp_good, language="cpp", source_name="mp_good.cpp")
    assert rep_good.all_models_robust is True

    rust_race = """
    static mut SHARED_BUF: u64 = 0;
    """
    rep_race = audit_rust_or_cpp_source(
        rust_race, language="rust", models=(ModelKind.RC11,), source_name="race.rs"
    )
    assert rep_race["accepted"] is False
    assert rep_race["status"] == "DATA_RACE_UB_REJECTED"


def test_optional_live_keymend_readonly_zero_writes() -> None:
    env_path = os.environ.get("WEAKMEMCERT_KEYMEND_INJECT_RS", "").strip()
    if not env_path:
        return
    p = Path(env_path)
    if not p.is_file():
        return
    st0 = p.stat()
    sha0 = hashlib.sha256(p.read_bytes()).hexdigest()
    rep, raw = audit_source_file_readonly(p, language="rust")
    st1 = p.stat()
    sha1 = hashlib.sha256(p.read_bytes()).hexdigest()
    assert sha0 == sha1
    assert st0.st_mtime_ns == st1.st_mtime_ns
    assert rep.all_models_robust is True
    assert not audit_source_text(
        downgrade_source_to_relaxed(raw), language="rust"
    ).all_models_robust
