/-
WeakMemCert v1.0.0 — Axiom Audit Gate (VerifyAxioms.lean)
Audits every public theorem across all 5 Pure-Init Lean 4.37.0 modules.
Expected: 0 sorryAx, 0 Lean.ofReduceBool, 0 Classical.choice, 0 custom axioms.
-/

import WeakMemCert

-- Module 1: KATMemoryCore (10 theorems)
#print axioms WeakMemCert.reach_trans
#print axioms WeakMemCert.reach_mono
#print axioms WeakMemCert.irreflexive_anti_mono
#print axioms WeakMemCert.acyclic_anti_mono
#print axioms WeakMemCert.acyclic_restrict
#print axioms WeakMemCert.irreflexive_restrict
#print axioms WeakMemCert.relUnion_mono_left
#print axioms WeakMemCert.six_canonical_models_prefix_closed
#print axioms WeakMemCert.rlx_not_prefix_closed
#print axioms WeakMemCert.checkCandidate_rejects_rlx

-- Module 2: RobustnessAndFences (25 theorems)
#print axioms WeakMemCert.bug1_tso_sb_unfenced_weak_allowed
#print axioms WeakMemCert.bug1b_tso_sb_single_fence_still_violates
#print axioms WeakMemCert.bug1b_tso_sb_single_fence_t2_still_violates
#print axioms WeakMemCert.wm1_tso_sb_dual_fence_robust
#print axioms WeakMemCert.wm1_tso_sb_dual_fence_verdict
#print axioms WeakMemCert.bug2_rlx_mp_stale_data_allowed
#print axioms WeakMemCert.wm2_ra_mp_rel_acq_forbids_stale
#print axioms WeakMemCert.wm2_rc11_mp_rel_acq_forbids_stale
#print axioms WeakMemCert.wm2_armv8_mp_rel_acq_forbids_stale
#print axioms WeakMemCert.bug3_ra_iriw_allowed_despite_rel_acq
#print axioms WeakMemCert.wm3_rc11_seqcst_forbids_iriw
#print axioms WeakMemCert.armv8_mca_rel_acq_forbids_iriw
#print axioms WeakMemCert.bug4_rlx_lb_oota_allowed
#print axioms WeakMemCert.bug4_lb_has_po_rf_cycle
#print axioms WeakMemCert.wm4_rc11_nta_forbids_lb
#print axioms WeakMemCert.pso_mp_unfenced_ww_allowed
#print axioms WeakMemCert.pso_mp_sfence_forbids_weak
#print axioms WeakMemCert.rc11_data_race_rejected
#print axioms WeakMemCert.acq_only_rmw_no_release_sync
#print axioms WeakMemCert.keymend_acqrel_robust_all_models
#print axioms WeakMemCert.ocaml_mp_atomic_flag_restores_sc
#print axioms WeakMemCert.wm5a_fence_lattice_monotone
#print axioms WeakMemCert.wm5a_robustness_upward_closed
#print axioms WeakMemCert.wm5a_minimal_cut_optimality
#print axioms WeakMemCert.sb_dual_fence_cost_minimal

-- Module 3: DRedCycleSoundness (9 theorems)
#print axioms WeakMemCert.dred_unaffected_survives
#print axioms WeakMemCert.dred_no_ghost_edge
#print axioms WeakMemCert.dred_equiv_full_tc
#print axioms WeakMemCert.dred_zero_ghost_cycle
#print axioms WeakMemCert.dred_alt_cycle_preserved
#print axioms WeakMemCert.dred_retract_preserves_acyclic
#print axioms WeakMemCert.dred_diamond_one_delete_parity
#print axioms WeakMemCert.dred_diamond_both_delete_zero_ghost
#print axioms WeakMemCert.dred_sb_retraction_parity

-- Module 4: CoarserDPORQuotient (8 theorems)
#print axioms WeakMemCert.wm5b_rf_co_preserves_fr
#print axioms WeakMemCert.reach_congr
#print axioms WeakMemCert.wm5b_rf_co_preserves_eco
#print axioms WeakMemCert.wm5b_rf_co_preserves_sc_acyclic
#print axioms WeakMemCert.wm5b_rf_co_preserves_kat_consistency
#print axioms WeakMemCert.mazurkiewicz_refines_rf_co
#print axioms WeakMemCert.bug5_rf_only_overcoarsening_refutation
#print axioms WeakMemCert.bug5_abstract_rf_only_does_not_determine_fr

-- Module 5: InhabitationAndRefinement (10 theorems)
#print axioms WeakMemCert.inhabitation_wm1_sb
#print axioms WeakMemCert.inhabitation_wm2_mp
#print axioms WeakMemCert.inhabitation_wm3_iriw
#print axioms WeakMemCert.inhabitation_wm4_lb
#print axioms WeakMemCert.inhabitation_wm5a_monotone
#print axioms WeakMemCert.inhabitation_wm5b_and_bug5
#print axioms WeakMemCert.inhabitation_keymend_handshake
#print axioms WeakMemCert.golden_vectors_all_pass
#print axioms WeakMemCert.tso_rwc_fenced_t3_robust
#print axioms WeakMemCert.ra_wrc_unfenced_allowed
