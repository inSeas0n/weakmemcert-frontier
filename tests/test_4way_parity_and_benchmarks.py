"""4-way semantic-fidelity parity, 24/24 litmus benchmarks, DRed & AVX-512F verification tests."""

from __future__ import annotations

import os

from weakmemcert.dred_cycles import DRedCycleEngine
from weakmemcert.ir import (
    CheckVerdict,
    ModelKind,
    build_benchmark_suite_24,
    edges_to_bitrows,
    eval_kat_graph_py,
    tc_bits,
)
from weakmemcert.native_bridge import get_native_core
from weakmemcert.verify import verify_golden_vectors_4way
from weakmemcert.z3_synth import synthesize_minimal_fences_z3


def test_four_way_golden_vector_parity_and_live_litmus() -> None:
    rep = verify_golden_vectors_4way(run_live_litmus=True, litmus_iters=15_000)
    assert rep["all_pass"] is True, f"4-way parity failed: {rep}"
    assert rep["kat_cases_checked"] == 24
    assert rep["kat_mismatches"] == []
    assert rep["dred_cases_checked"] == 3
    assert rep["dred_mismatches"] == []
    assert rep["dpor_cases_checked"] == 1
    assert rep["dpor_mismatches"] == []
    assert rep["fence_opt_cases_checked"] == 4
    assert rep["fence_mismatches"] == []
    assert rep["z3_sb_tso_min_cost_2_verified"] is True
    assert isinstance(rep["cpu_features"]["compiled_avx512f"], bool)
    assert isinstance(rep["cpu_features"]["runtime_avx512f"], bool)
    if os.name == "nt":
        assert rep["cpu_features"]["compiled_avx512f"] is True
        assert rep["cpu_features"]["runtime_avx512f"] is True
    assert rep["live_litmus"]["all_sound_subset"] is True


def test_all_24_litmus_and_lockfree_benchmarks_across_6_models() -> None:
    native = get_native_core()
    suite = build_benchmark_suite_24()
    assert len(suite) == 24
    models_seen = {b.model for b in suite}
    protocols_seen = {b.protocol for b in suite}
    assert models_seen == {
        ModelKind.TSO,
        ModelKind.PSO,
        ModelKind.RA,
        ModelKind.RC11,
        ModelKind.ARMV8_MCA,
        ModelKind.OCAML,
    }
    assert len(protocols_seen) == 14

    for b in suite:
        # Initial Python vs C++20/AVX-512F bit-for-bit parity
        py0 = eval_kat_graph_py(b.graph, b.model)
        cpp0 = native.eval_kat_graph(b.graph, b.model)
        assert py0 == cpp0, f"Initial parity mismatch on {b.bench_id}"

        # Z3 minimal-cost fence / ordering synthesis
        syn = synthesize_minimal_fences_z3(
            b.graph, b.model, b.repair_slots, extra_graphs=b.extra_graphs
        )
        assert (syn.initial_verdict == CheckVerdict.ROBUST) == b.expected_initially_robust
        assert (syn.repaired_verdict == CheckVerdict.ROBUST) == b.expected_repairable
        assert syn.total_cost == b.expected_min_cost, (
            f"{b.bench_id}: got cost {syn.total_cost}, expected {b.expected_min_cost}"
        )
        assert syn.optimality_verified is True

        # Cross-verify repaired graph via C++20/AVX-512F DLL including canonical cert_sha256
        cpp_rep = native.eval_kat_graph(syn.repaired_graph, b.model)
        assert cpp_rep.verdict == CheckVerdict.ROBUST
        assert cpp_rep.has_data_race is False
        assert cpp_rep.cert_sha256 == syn.cert_sha256


def test_dred_retraction_exact_parity_python_vs_avx512_vs_full_tc() -> None:
    native = get_native_core()
    base_edges = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2), (4, 5), (5, 4)]
    eng = DRedCycleEngine(6, base_edges)
    assert eng.has_cycle is True

    # Delete (0, 1): cycle 0->3->2->0 and 4->5->4 both survive
    base_r = edges_to_bitrows(6, base_edges)
    old_tc = tc_bits(base_r, 6)
    del1 = [(0, 1)]
    rec1 = eng.retract(del1)
    cpp1 = native.dred_retract_bitset64(base_r, old_tc, edges_to_bitrows(6, del1), 6)
    assert rec1.exact_parity_with_full_tc is True
    assert rec1.dred_has_cycle is True
    assert list(rec1.dred_tc_rows) == cpp1

    # Delete (0, 3) and (4, 5): all cycles eliminated
    base2 = list(eng.base_rows)
    old_tc2 = list(eng.tc_rows)
    del2 = [(0, 3), (4, 5)]
    rec2 = eng.retract(del2)
    cpp2 = native.dred_retract_bitset64(base2, old_tc2, edges_to_bitrows(6, del2), 6)
    assert rec2.exact_parity_with_full_tc is True
    assert rec2.dred_has_cycle is False
    assert list(rec2.dred_tc_rows) == cpp2
