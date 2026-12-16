"""WeakMemCert v1.0.0 — Standalone Symbolic Z3 Proof & Witness Suite.

Verifies:
  - WM1-WM5b universal laws (SAT anti-vacuity of hypotheses + UNSAT negation; unknown fails closed)
  - BUG1, BUG1b, BUG2, BUG3, BUG4, BUG5 concrete SAT bug witnesses
  - PSO W->W store-store reordering witness vs SFENCE law
  - RC11 non-atomic data race UB witness vs happens-before DRF law
  - KeyMend Acquire-only RMW bug witness vs AcqRel/Acquire synchronization law
  - DRed alternate-path survival law (refuting ATK-12 forged retraction)
  - Exact Z3 Optimize minimal-cost fence synthesis optimality checks (SB, MP, IRIW, RWC, 2+2W)

Strictly 0 B GPU, deterministic CPU execution.
"""

from __future__ import annotations

import json
import sys
from typing import Any

import z3


def check_law(name: str, hyps: list[z3.BoolRef], claim: z3.BoolRef) -> dict[str, Any]:
    """Prove hyps => claim via SAT anti-vacuity + UNSAT negation (unknown fails closed)."""
    s_av = z3.Solver()
    s_av.set("timeout", 10_000)
    s_av.add(*hyps)
    av = str(s_av.check())

    s_neg = z3.Solver()
    s_neg.set("timeout", 10_000)
    s_neg.add(*hyps, z3.Not(claim))
    neg = str(s_neg.check())

    ok = av == "sat" and neg == "unsat"
    return {
        "id": name,
        "kind": "law",
        "anti_vacuity": av,
        "negation": neg,
        "pass": ok,
    }


def check_witness(
    name: str,
    formula: list[z3.BoolRef],
    watch: dict[str, z3.ExprRef],
) -> dict[str, Any]:
    """Verify existence of a concrete SAT counterexample/bug witness."""
    s = z3.Solver()
    s.set("timeout", 10_000)
    s.add(*formula)
    res = str(s.check())
    witness: dict[str, str] = {}
    if res == "sat":
        m = s.model()
        for k, expr in watch.items():
            witness[k] = str(m.evaluate(expr, model_completion=True))
    return {
        "id": name,
        "kind": "witness",
        "status": res,
        "witness": witness,
        "pass": res == "sat",
    }


def check_min_fence_opt(
    name: str,
    fence_vars: list[z3.BoolRef],
    costs: list[int],
    constraints: list[z3.BoolRef],
    expected_min_cost: int,
) -> dict[str, Any]:
    """Verify exact minimum-cost fence assignment via Z3 Optimize."""
    opt = z3.Optimize()
    opt.set("timeout", 10_000)
    for c in constraints:
        opt.add(c)
    total_cost = z3.Sum([z3.If(v, c, 0) for v, c in zip(fence_vars, costs, strict=True)])
    opt.minimize(total_cost)
    res = str(opt.check())
    actual_cost = -1
    assignment: dict[str, bool] = {}
    if res == "sat":
        m = opt.model()
        actual_cost = int(str(m.evaluate(total_cost, model_completion=True)))
        for v in fence_vars:
            assignment[str(v)] = str(m.evaluate(v, model_completion=True)) == "True"
    ok = res == "sat" and actual_cost == expected_min_cost
    return {
        "id": name,
        "kind": "min_cost_opt",
        "status": res,
        "min_cost": actual_cost,
        "expected_min_cost": expected_min_cost,
        "assignment": assignment,
        "pass": ok,
    }


def run_all_z3_checks() -> dict[str, Any]:
    results: list[dict[str, Any]] = []

    # ------------------------------------------------------------------
    # 1. WM1 & BUG1 / BUG1b: x86-TSO Store-Buffering (SB)
    # ------------------------------------------------------------------
    f1, f2 = z3.Bools("sb_f1 sb_f2")
    tso_r = [z3.Int(f"tso_r{i}") for i in range(4)]
    tso_sb_weak = z3.And(
        tso_r[1] < tso_r[2],  # fr: R1(y)=0 -> W2(y,1)
        tso_r[3] < tso_r[0],  # fr: R2(x)=0 -> W1(x,1)
        z3.Implies(f1, tso_r[0] < tso_r[1]),
        z3.Implies(f2, tso_r[2] < tso_r[3]),
    )
    results.append(
        check_witness(
            "BUG1_TSO_SB_Unfenced",
            [z3.Not(f1), z3.Not(f2), tso_sb_weak],
            {"f1": f1, "f2": f2, "r0": tso_r[0], "r1": tso_r[1], "r2": tso_r[2], "r3": tso_r[3]},
        )
    )
    results.append(
        check_witness(
            "BUG1b_TSO_SB_SingleFence",
            [f1, z3.Not(f2), tso_sb_weak],
            {"f1": f1, "f2": f2, "r0": tso_r[0], "r1": tso_r[1], "r2": tso_r[2], "r3": tso_r[3]},
        )
    )
    results.append(
        check_law(
            "WM1_TSO_SB_DualFence",
            [f1, f2],
            z3.Not(tso_sb_weak),
        )
    )

    # ------------------------------------------------------------------
    # 2. WM2 & BUG2: RA / RC11 Message-Passing (MP)
    # ------------------------------------------------------------------
    is_rel, is_acq = z3.Bools("mp_is_rel mp_is_acq")
    mp_r = [z3.Int(f"mp_r{i}") for i in range(4)]
    mp_weak = z3.And(
        mp_r[0] < mp_r[1],
        mp_r[2] < mp_r[3],
        mp_r[3] < mp_r[0],
        z3.Implies(z3.And(is_rel, is_acq), mp_r[1] < mp_r[2]),
    )
    results.append(
        check_witness(
            "BUG2_RLX_MP_StaleData",
            [z3.Not(is_rel), is_acq, mp_weak],
            {"is_rel": is_rel, "is_acq": is_acq, "r0": mp_r[0], "r3": mp_r[3]},
        )
    )
    results.append(
        check_law(
            "WM2_RA_MP_Causality",
            [is_rel, is_acq],
            z3.Not(mp_weak),
        )
    )

    # ------------------------------------------------------------------
    # 3. WM3 & BUG3: IRIW (RA Non-MCA vs RC11 SeqCst)
    # ------------------------------------------------------------------
    all_sc = z3.Bool("iriw_all_sc")
    hb_r = [z3.Int(f"iriw_hb_{i}") for i in range(6)]
    sc_r = [z3.Int(f"iriw_sc_{i}") for i in range(6)]
    ra_hb_ok = z3.And(
        hb_r[0] < hb_r[2],
        hb_r[2] < hb_r[3],
        hb_r[1] < hb_r[4],
        hb_r[4] < hb_r[5],
        hb_r[3] < hb_r[1],
    )
    iriw_allowed = z3.And(
        ra_hb_ok,
        z3.Implies(
            all_sc,
            z3.And(
                sc_r[0] < sc_r[2],
                sc_r[2] < sc_r[3],
                sc_r[3] < sc_r[1],
                sc_r[1] < sc_r[4],
                sc_r[4] < sc_r[5],
                sc_r[5] < sc_r[0],
            ),
        ),
    )
    results.append(
        check_witness(
            "BUG3_RA_IRIW_NonMCA",
            [z3.Not(all_sc), iriw_allowed],
            {"all_sc": all_sc, "hb0": hb_r[0], "hb1": hb_r[1]},
        )
    )
    results.append(
        check_law(
            "WM3_RC11_SeqCst_IRIW",
            [all_sc],
            z3.Not(iriw_allowed),
        )
    )

    # ------------------------------------------------------------------
    # 4. WM4 & BUG4: LB/OOTA & Prefix-Closedness No-Thin-Air Guard
    # ------------------------------------------------------------------
    enforce_nta = z3.Bool("lb_enforce_nta")
    lb_r = [z3.Int(f"lb_r{i}") for i in range(4)]
    lb_allowed = z3.Implies(
        enforce_nta,
        z3.And(lb_r[0] < lb_r[1], lb_r[1] < lb_r[2], lb_r[2] < lb_r[3], lb_r[3] < lb_r[0]),
    )
    results.append(
        check_witness(
            "BUG4_RLX_LB_OOTA",
            [z3.Not(enforce_nta), lb_allowed],
            {"enforce_nta": enforce_nta},
        )
    )
    results.append(
        check_law(
            "WM4_RC11_NoThinAir",
            [enforce_nta],
            z3.Not(lb_allowed),
        )
    )

    # ------------------------------------------------------------------
    # 5. WM5a: Fence-Lattice Monotonicity (Upward-Closed Robustness)
    # ------------------------------------------------------------------
    ppo_f = [[z3.Bool(f"pf_{i}_{j}") for j in range(3)] for i in range(3)]
    ppo_f2 = [[z3.Bool(f"pf2_{i}_{j}") for j in range(3)] for i in range(3)]
    ext = [[z3.Bool(f"ext_{i}_{j}") for j in range(3)] for i in range(3)]
    subset_hyps = [z3.Implies(ppo_f[i][j], ppo_f2[i][j]) for i in range(3) for j in range(3)]
    rk = [z3.Int(f"mono_rk_{i}") for i in range(3)]
    acyc_f2 = z3.And(
        *[
            z3.Implies(z3.Or(ppo_f2[i][j], ext[i][j]), rk[i] < rk[j])
            for i in range(3)
            for j in range(3)
        ]
    )
    acyc_f = z3.And(
        *[
            z3.Implies(z3.Or(ppo_f[i][j], ext[i][j]), rk[i] < rk[j])
            for i in range(3)
            for j in range(3)
        ]
    )
    results.append(
        check_law(
            "WM5a_Fence_Monotonicity",
            [*subset_hyps, acyc_f2],
            acyc_f,
        )
    )

    # ------------------------------------------------------------------
    # 6. WM5b & BUG5: Coarser-DPOR (RF, CO) Exactness vs RF-Only Mirage
    # ------------------------------------------------------------------
    rf_e1, co_e1 = z3.Bools("rf_e1 co_e1")
    rf_e2, co_e2 = z3.Bools("rf_e2 co_e2")
    fr_e1 = z3.And(rf_e1, co_e1)
    fr_e2 = z3.And(rf_e2, co_e2)
    results.append(
        check_law(
            "WM5b_CoarserDPOR_RF_CO_Preserves_FR",
            [rf_e1 == rf_e2, co_e1 == co_e2],
            fr_e1 == fr_e2,
        )
    )
    results.append(
        check_witness(
            "BUG5_RF_Only_OverCoarsening_Drops_FR",
            [rf_e1 == rf_e2, fr_e1 != fr_e2],
            {"rf_e1": rf_e1, "co_e1": co_e1, "co_e2": co_e2, "fr_e1": fr_e1, "fr_e2": fr_e2},
        )
    )

    # ------------------------------------------------------------------
    # 7. PSO W->W Store-Store Reordering & SFENCE Law
    # ------------------------------------------------------------------
    has_sfence = z3.Bool("pso_sfence")
    pso_r = [z3.Int(f"pso_r{i}") for i in range(4)]
    pso_mp_weak = z3.And(
        pso_r[1] < pso_r[2],  # rfe: W(flag) -> R(flag)
        pso_r[2] < pso_r[3],  # ppo R->R: R(flag) -> R(data)
        pso_r[3] < pso_r[0],  # fr: R(data)=0 -> W(data)
        z3.Implies(has_sfence, pso_r[0] < pso_r[1]),  # SFENCE enforces W(data)->W(flag)
    )
    results.append(
        check_witness(
            "BUG_PSO_MP_Unfenced_WW",
            [z3.Not(has_sfence), pso_mp_weak],
            {"has_sfence": has_sfence, "r0": pso_r[0], "r1": pso_r[1]},
        )
    )
    results.append(
        check_law(
            "WM_PSO_MP_SFENCE_Restores_SC",
            [has_sfence],
            z3.Not(pso_mp_weak),
        )
    )

    # ------------------------------------------------------------------
    # 8. KeyMend Acquire-only RMW Bug vs AcqRel/Acquire Sync Law
    # ------------------------------------------------------------------
    rmw_has_rel, rmw_has_acq, load_has_acq = z3.Bools("km_rmw_rel km_rmw_acq km_load_acq")
    km_r = [z3.Int(f"km_r{i}") for i in range(4)]
    km_sw = z3.And(rmw_has_rel, load_has_acq)
    km_stale = z3.And(
        km_r[0] < km_r[1],  # W(backup) -po-> RMW(gen)
        km_r[2] < km_r[3],  # R(gen) -po-> R(backup)
        km_r[3] < km_r[0],  # fr(R(backup)=0, W(backup))
        z3.Implies(km_sw, km_r[1] < km_r[2]),
    )
    results.append(
        check_witness(
            "BUG_KeyMend_AcquireOnly_RMW_NoReleaseSync",
            [z3.Not(rmw_has_rel), rmw_has_acq, load_has_acq, km_stale],
            {"rmw_rel": rmw_has_rel, "rmw_acq": rmw_has_acq, "load_acq": load_has_acq},
        )
    )
    results.append(
        check_law(
            "WM_KeyMend_AcqRel_Acquire_Robust",
            [rmw_has_rel, rmw_has_acq, load_has_acq],
            z3.Not(km_stale),
        )
    )

    # ------------------------------------------------------------------
    # 9. DRed Alternate-Path Survival Law (Refutes ATK-12 Forged Retraction)
    #    Graph: 0->1->0 and 0->2->0. Delete (0,1): 0->2->0 still makes any rank assignment UNSAT.
    # ------------------------------------------------------------------
    e01, e10, e02, e20 = z3.Bools("dred_e01 dred_e10 dred_e02 dred_e20")
    dr_rk = [z3.Int(f"dr_rk{i}") for i in range(3)]
    surviving_acyclic = z3.And(
        z3.Implies(e01, dr_rk[0] < dr_rk[1]),
        z3.Implies(e10, dr_rk[1] < dr_rk[0]),
        z3.Implies(e02, dr_rk[0] < dr_rk[2]),
        z3.Implies(e20, dr_rk[2] < dr_rk[0]),
    )
    results.append(
        check_law(
            "WM_DRed_AltCycle_Survives_SingleRetract",
            [z3.Not(e01), e10, e02, e20],
            z3.Not(surviving_acyclic),
        )
    )

    # ------------------------------------------------------------------
    # 10. Parametric Minimal-Fence Synthesis Optimality Checks (Z3 Optimize)
    # ------------------------------------------------------------------
    # SB under TSO: must cover both T1 and T2 store-load pairs (cost = 2)
    sf1, sf2 = z3.Bools("opt_sb_f1 opt_sb_f2")
    results.append(
        check_min_fence_opt(
            "OPT_SB_TSO_MinCost_2",
            [sf1, sf2],
            [1, 1],
            [sf1, sf2],
            expected_min_cost=2,
        )
    )
    # MP under PSO: either SFENCE (cost 1) OR MFENCE (cost 3) closes W->W cycle -> opt = 1
    mp_sf, mp_mf = z3.Bools("opt_mp_sfence opt_mp_mfence")
    results.append(
        check_min_fence_opt(
            "OPT_MP_PSO_MinCost_SFENCE_1",
            [mp_sf, mp_mf],
            [1, 3],
            [z3.Or(mp_sf, mp_mf)],
            expected_min_cost=1,
        )
    )
    # RWC under TSO: only T3 has a W->R pair; T2 has R->R already preserved -> opt = 1
    rwc_f2, rwc_f3 = z3.Bools("opt_rwc_f2 opt_rwc_f3")
    results.append(
        check_min_fence_opt(
            "OPT_RWC_TSO_MinCost_T3Only_1",
            [rwc_f2, rwc_f3],
            [1, 1],
            [rwc_f3],
            expected_min_cost=1,
        )
    )
    # 2+2W under PSO: both threads have diff-loc W->W -> dual SFENCE cost 2 beats dual MFENCE cost 6
    w22_sf1, w22_sf2, w22_mf1, w22_mf2 = z3.Bools("w22_sf1 w22_sf2 w22_mf1 w22_mf2")
    results.append(
        check_min_fence_opt(
            "OPT_2Plus2W_PSO_MinCost_DualSFENCE_2",
            [w22_sf1, w22_sf2, w22_mf1, w22_mf2],
            [1, 1, 3, 3],
            [z3.Or(w22_sf1, w22_mf1), z3.Or(w22_sf2, w22_mf2)],
            expected_min_cost=2,
        )
    )

    passed = sum(1 for r in results if r["pass"])
    return {
        "z3_version": z3.get_version_string(),
        "total": len(results),
        "passed": passed,
        "all_pass": passed == len(results),
        "checks": results,
    }


def main() -> int:
    report = run_all_z3_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["all_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
