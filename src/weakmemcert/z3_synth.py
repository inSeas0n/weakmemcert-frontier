"""WeakMemCert v1.0.0 — Z3 Counterexample & Exact Minimum-Cost Fence Synthesizer.

Uses WM5a upward-closedness (fence-lattice monotonicity) and Z3 Optimize over
bad-cycle cut-sets to synthesize provably minimum-cost fence / atomic-ordering
repairs across all 6 prefix-closed KAT models, failing closed on non-prefix-closed
models (UNDECIDABLE_MODEL_REJECTED) and RC11 non-atomic data races.
"""

from __future__ import annotations

from dataclasses import dataclass

import z3

from weakmemcert.ir import (
    CheckVerdict,
    Event,
    ExecGraph,
    FenceKind,
    LitmusBenchmark,
    MemOrder,
    ModelKind,
    RepairSlot,
    eval_kat_graph_py,
    is_prefix_closed_model,
)


@dataclass(frozen=True)
class SynthesisResult:
    model: ModelKind
    status: str  # ALREADY_ROBUST | REPAIRED_OPTIMAL | UNREPAIRABLE | UNDECIDABLE | DATA_RACE
    initial_verdict: CheckVerdict
    repaired_verdict: CheckVerdict
    selected_slots: tuple[RepairSlot, ...]
    total_cost: int
    optimality_verified: bool
    repaired_graph: ExecGraph
    cert_sha256: str
    explored_candidates: int


def _fence_rank(fk: FenceKind) -> int:
    ranks = {
        FenceKind.NONE: 0,
        FenceKind.SFENCE: 1,
        FenceKind.LFENCE: 1,
        FenceKind.DMB_ST: 1,
        FenceKind.DMB_LD: 1,
        FenceKind.DMB_ISH: 2,
        FenceKind.MFENCE: 3,
        FenceKind.SC_FENCE: 3,
    }
    return ranks[fk]


def _order_rank(o: MemOrder) -> int:
    return int(o)


def apply_repair_slots(graph: ExecGraph, slots: tuple[RepairSlot, ...]) -> ExecGraph:
    """Apply a set of fence / atomic-ordering upgrade slots monotonically to an ExecGraph."""
    events_by_id: dict[int, Event] = {e.eid: e for e in graph.events}
    for slot in slots:
        cur = events_by_id[slot.event_id]
        if slot.upgrade_kind == "fence":
            new_fk = (
                slot.target_fence
                if _fence_rank(slot.target_fence) >= _fence_rank(cur.fence_kind)
                else cur.fence_kind
            )
            events_by_id[slot.event_id] = Event(
                eid=cur.eid,
                tid=cur.tid,
                loc=cur.loc,
                kind=cur.kind,
                order=cur.order,
                fence_kind=new_fk,
                label=cur.label,
            )
        elif slot.upgrade_kind == "order":
            new_ord = (
                slot.target_order
                if _order_rank(slot.target_order) >= _order_rank(cur.order)
                else cur.order
            )
            events_by_id[slot.event_id] = Event(
                eid=cur.eid,
                tid=cur.tid,
                loc=cur.loc,
                kind=cur.kind,
                order=new_ord,
                fence_kind=cur.fence_kind,
                label=cur.label,
            )
        else:
            raise ValueError(f"Unknown upgrade_kind: {slot.upgrade_kind!r}")
    return graph.with_event_updates(events_by_id)


def synthesize_minimal_fences_z3(
    graph: ExecGraph,
    model: ModelKind,
    repair_slots: tuple[RepairSlot, ...],
    extra_graphs: tuple[ExecGraph, ...] = (),
) -> SynthesisResult:
    """Synthesize a globally minimum-cost fence / atomic-ordering repair using Z3 Optimize CEGIS.

    Algorithm (exact under WM5a upward-closedness):
      1. Fail closed if `model` is not prefix-closed (arXiv:2611.22663).
      2. Evaluate `graph`; if RC11 non-atomic data race is detected, fail closed.
      3. If already SC-robust (`verdict == ROBUST`), return zero-cost optimal repair immediately.
      4. Maintain a Z3 Optimize solver with Boolean variables `x_i` (selecting slot `i`) minimizing
         `sum_i cost_i * x_i`, plus at-most-one constraint per `(event_id, upgrade_kind)` when
         multiple mutually exclusive upgrades target the same slot.
      5. CEGIS loop: ask Z3 Optimize for the lowest-cost candidate assignment `S`.
         - Evaluate `apply_repair_slots(graph, S)` via the exact KAT evaluator.
         - If `ROBUST`: by Z3 Optimize minimality and WM5a monotonicity, `S` is PROVABLY globally
           cost-optimal! Every cheaper subset was already blocked by a prior CEGIS blocking clause.
         - If `NON_ROBUST`: add the WM5a downward-blocking clause `Or(not x_j for j not in S)`
           (specifically, any valid repair MUST enable at least one upgrade NOT active in `S`,
           because `T subseteq S` is also non-robust by WM5a monotonicity!).
    """
    if not is_prefix_closed_model(model):
        res0 = eval_kat_graph_py(graph, model)
        return SynthesisResult(
            model=model,
            status="UNDECIDABLE_MODEL_REJECTED",
            initial_verdict=res0.verdict,
            repaired_verdict=res0.verdict,
            selected_slots=(),
            total_cost=0,
            optimality_verified=False,
            repaired_graph=graph,
            cert_sha256=res0.cert_sha256,
            explored_candidates=0,
        )

    all_graphs = (graph, *extra_graphs)
    init_results = [eval_kat_graph_py(g, model) for g in all_graphs]
    init_res = init_results[0]
    if any(r.has_data_race for r in init_results):
        return SynthesisResult(
            model=model,
            status="DATA_RACE_UB_REJECTED",
            initial_verdict=CheckVerdict.NON_ROBUST,
            repaired_verdict=CheckVerdict.NON_ROBUST,
            selected_slots=(),
            total_cost=0,
            optimality_verified=False,
            repaired_graph=graph,
            cert_sha256=init_res.cert_sha256,
            explored_candidates=1,
        )

    if all(r.verdict == CheckVerdict.ROBUST for r in init_results):
        return SynthesisResult(
            model=model,
            status="ALREADY_ROBUST",
            initial_verdict=CheckVerdict.ROBUST,
            repaired_verdict=CheckVerdict.ROBUST,
            selected_slots=(),
            total_cost=0,
            optimality_verified=True,
            repaired_graph=graph,
            cert_sha256=init_res.cert_sha256,
            explored_candidates=1,
        )

    if not repair_slots:
        return SynthesisResult(
            model=model,
            status="UNREPAIRABLE",
            initial_verdict=init_res.verdict,
            repaired_verdict=init_res.verdict,
            selected_slots=(),
            total_cost=0,
            optimality_verified=True,
            repaired_graph=graph,
            cert_sha256=init_res.cert_sha256,
            explored_candidates=1,
        )

    # Z3 Optimize CEGIS over WM5a upward-closed lattice
    slot_vars = [z3.Bool(f"slot_{idx}_{s.slot_id}") for idx, s in enumerate(repair_slots)]
    opt = z3.Optimize()
    opt.set("timeout", 10_000)

    # At most one upgrade per (event_id, upgrade_kind) so costs never double-count the same event
    grouped: dict[tuple[int, str], list[int]] = {}
    for idx, slot in enumerate(repair_slots):
        grouped.setdefault((slot.event_id, slot.upgrade_kind), []).append(idx)
    for idxs in grouped.values():
        if len(idxs) > 1:
            opt.add(z3.PbLe([(slot_vars[i], 1) for i in idxs], 1))

    cost_expr = z3.Sum(
        [z3.If(v, s.cost, 0) for v, s in zip(slot_vars, repair_slots, strict=True)]
    )
    opt.minimize(cost_expr)

    explored = 0
    max_iters = 1 << min(len(repair_slots), 14)

    while explored < max_iters:
        chk = opt.check()
        if chk != z3.sat:
            return SynthesisResult(
                model=model,
                status="UNREPAIRABLE",
                initial_verdict=init_res.verdict,
                repaired_verdict=init_res.verdict,
                selected_slots=(),
                total_cost=0,
                optimality_verified=(chk == z3.unsat),
                repaired_graph=graph,
                cert_sha256=init_res.cert_sha256,
                explored_candidates=explored,
            )

        m = opt.model()
        chosen_idxs = [
            i
            for i, v in enumerate(slot_vars)
            if str(m.evaluate(v, model_completion=True)) == "True"
        ]
        chosen_slots = tuple(repair_slots[i] for i in chosen_idxs)
        cand_graphs = [apply_repair_slots(g, chosen_slots) for g in all_graphs]
        cand_results = [eval_kat_graph_py(cg, model) for cg in cand_graphs]
        cand_graph = cand_graphs[0]
        cand_res = cand_results[0]
        explored += 1

        if all(r.verdict == CheckVerdict.ROBUST and not r.has_data_race for r in cand_results):
            total_cost = sum(s.cost for s in chosen_slots)
            return SynthesisResult(
                model=model,
                status="REPAIRED_OPTIMAL",
                initial_verdict=init_res.verdict,
                repaired_verdict=cand_res.verdict,
                selected_slots=chosen_slots,
                total_cost=total_cost,
                optimality_verified=True,
                repaired_graph=cand_graph,
                cert_sha256=cand_res.cert_sha256,
                explored_candidates=explored,
            )

        # WM5a downward-blocking clause: any stronger repair MUST turn on at least one
        # slot NOT currently chosen (if all non-chosen slots stayed False, it's <= current).
        unchosen = [slot_vars[i] for i in range(len(repair_slots)) if i not in chosen_idxs]
        if not unchosen:
            # Even enabling every single slot failed -> unrepairable
            return SynthesisResult(
                model=model,
                status="UNREPAIRABLE",
                initial_verdict=init_res.verdict,
                repaired_verdict=cand_res.verdict,
                selected_slots=(),
                total_cost=0,
                optimality_verified=True,
                repaired_graph=graph,
                cert_sha256=init_res.cert_sha256,
                explored_candidates=explored,
            )
        opt.add(z3.Or(*unchosen))

    return SynthesisResult(
        model=model,
        status="UNREPAIRABLE",
        initial_verdict=init_res.verdict,
        repaired_verdict=init_res.verdict,
        selected_slots=(),
        total_cost=0,
        optimality_verified=False,
        repaired_graph=graph,
        cert_sha256=init_res.cert_sha256,
        explored_candidates=explored,
    )


def verify_benchmark_synthesis(bench: LitmusBenchmark) -> dict[str, object]:
    """Run synthesis on a LitmusBenchmark and verify against expected cost/status."""
    syn = synthesize_minimal_fences_z3(
        bench.graph,
        bench.model,
        bench.repair_slots,
        extra_graphs=bench.extra_graphs,
    )
    initially_robust = syn.initial_verdict == CheckVerdict.ROBUST
    repaired_ok = syn.repaired_verdict == CheckVerdict.ROBUST
    ok = (
        initially_robust == bench.expected_initially_robust
        and repaired_ok == bench.expected_repairable
        and syn.total_cost == bench.expected_min_cost
        and syn.optimality_verified
    )
    return {
        "bench_id": bench.bench_id,
        "protocol": bench.protocol,
        "model": bench.model.to_str(),
        "status": syn.status,
        "initially_robust": initially_robust,
        "repaired_robust": repaired_ok,
        "min_cost": syn.total_cost,
        "expected_min_cost": bench.expected_min_cost,
        "selected_slots": [s.slot_id for s in syn.selected_slots],
        "optimality_verified": syn.optimality_verified,
        "explored_candidates": syn.explored_candidates,
        "cert_sha256": syn.cert_sha256,
        "pass": ok,
    }
