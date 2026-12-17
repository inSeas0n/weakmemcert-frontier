import WeakMemCert

/-!
# The Theorems of WeakMemCert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Each definitional `example` shows by `rfl` how every predicate and operator used by the main
  theorems unfolds into primitive Lean `Init` types (`Nat`, `Bool`, `List`, `Prop`).
- Each theorem `example` restates all 28 curated headline theorems spanning all five proof modules
  (`KATMemoryCore`, `RobustnessAndFences`, `DRedCycleSoundness`, `CoarserDPORQuotient`, and
  `InhabitationAndRefinement`) and every core paper theorem family (`KAT Guard`, `WM1`–`WM4`,
  `BUG1`–`BUG5`, `PSO`, `RC11` DRF, `WM5a`, `DRed`, `WM5b`, and non-vacuity / golden refinement)
  with their full un-abbreviated types.
- Every `#guard_msgs` block fails the build unless every audited theorem matches its exact live
  axiom footprint strictly within `{propext, Classical.choice, Quot.sound}` (`27` zero-axiom `[]`,
  `1` `[propext]`-only; `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`,
  `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom axioms).
-/

open WeakMemCert

namespace WeakMemCert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example : Rel = (Nat → Nat → Prop) := rfl
example : AdjMat = List (List Bool) := rfl

example :
    isPrefixClosedModel .tso = true ∧
    isPrefixClosedModel .pso = true ∧
    isPrefixClosedModel .ra = true ∧
    isPrefixClosedModel .rc11 = true ∧
    isPrefixClosedModel .armv8Mca = true ∧
    isPrefixClosedModel .ocaml = true ∧
    isPrefixClosedModel .rlxUnsafe = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (R S : Nat → Nat → Prop) (x y : Nat) :
    relUnion R S x y = (R x y ∨ S x y) := rfl

example (R S : Nat → Nat → Prop) (x z : Nat) :
    relComp R S x z = (∃ y, R x y ∧ S y z) := rfl

example (R : Nat → Nat → Prop) (P : Nat → Prop) (x y : Nat) :
    relRestrict R P x y = (P x ∧ P y ∧ R x y) := rfl

example (R D : Nat → Nat → Prop) (x y : Nat) :
    relDiff R D x y = (R x y ∧ ¬ D x y) := rfl

example (R : Nat → Nat → Prop) :
    Irreflexive R = (∀ x, ¬ R x x) := rfl

example (R : Nat → Nat → Prop) :
    Acyclic R = Irreflexive (Reach R) := rfl

example (rf co : Nat → Nat → Prop) (r w2 : Nat) :
    frRel rf co r w2 = (r ≠ w2 ∧ ∃ w1, rf w1 r ∧ co w1 w2) := rfl

example (rf co : Nat → Nat → Prop) :
    ecoRel rf co = Reach (relUnion rf (relUnion co (frRel rf co))) := rfl

example (m : AdjMat) (i j : Nat) :
    matGet m i j = getBool (getRow m i) j := rfl

example (m : AdjMat) (n : Nat) :
    tcMat m n = warshallAux 0 n m := rfl

example (m : AdjMat) (n : Nat) :
    hasCycleMat m n = hasDiagMat (tcMat m n) := rfl

example (m : AdjMat) (n : Nat) :
    isAcyclicMat m n = !(hasCycleMat m n) := rfl

example (g : ExecGraph) :
    scConsistentBool g = isAcyclicMat (scMat g) g.numEvents := rfl

example (m : ModelKind) (g : ExecGraph) :
    isWeakViolationBool m g = (modelConsistentBool m g && !(scConsistentBool g)) := rfl

example (g : ExecGraph) :
    checkCandidateGraph .rlxUnsafe g = .undecidableModelRejected := rfl

example (Exec : Type) (Consistent SC : Exec → Prop) :
    IsSCRobust Consistent SC = (∀ e, Consistent e → SC e) := rfl

example (Fence Cut : Type) (hits : Fence → Cut → Prop) (cycles : Cut → Prop) (f : Fence) :
    HitsAllCycles hits cycles f = (∀ c, cycles c → hits f c) := rfl

example :
    sbFenceCost false false = 0 ∧
    sbFenceCost true false = 1 ∧
    sbFenceCost false true = 1 ∧
    sbFenceCost true true = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

example (R D : Nat → Nat → Prop) (a b : Nat) :
    MayDependOn R D a b =
      (∃ x y, D x y ∧ (a = x ∨ Reach R a x) ∧ (y = b ∨ Reach R y b)) := rfl

example (R D : Nat → Nat → Prop) (a b : Nat) :
    DRedMaintained R D a b =
      ((Reach R a b ∧ ¬ MayDependOn R D a b) ∨ Reach (relDiff R D) a b) := rfl

example (R S : Nat → Nat → Prop) :
    RelEq R S = (∀ x y, R x y ↔ S x y) := rfl

example (po rf co : Nat → Nat → Prop) :
    scAbstractRel po rf co = relUnion po (relUnion rf (relUnion co (frRel rf co))) := rfl

example (g1 g2 : ExecGraph) :
    SameRFCOGraph g1 g2 =
      (g1.numEvents = g2.numEvents ∧
       g1.events = g2.events ∧
       g1.po = g2.po ∧
       g1.dep = g2.dep ∧
       g1.rf = g2.rf ∧
       g1.co = g2.co) := rfl

example : verifyAllGoldenCases [] = true := rfl

/-! ## Family T1: KAT Prefix-Closed Guard & Relational Algebra (`KATMemoryCore.lean`) -/

example (R S : Nat → Nat → Prop) (hsub : ∀ x y, R x y → S x y)
    (a b : Nat) (h : Reach R a b) : Reach S a b :=
  reach_mono hsub h

example (R S : Nat → Nat → Prop) (hsub : ∀ x y, R x y → S x y)
    (hS : Acyclic S) : Acyclic R :=
  acyclic_anti_mono hsub hS

example :
    isPrefixClosedModel .tso = true ∧
    isPrefixClosedModel .pso = true ∧
    isPrefixClosedModel .ra = true ∧
    isPrefixClosedModel .rc11 = true ∧
    isPrefixClosedModel .armv8Mca = true ∧
    isPrefixClosedModel .ocaml = true :=
  six_canonical_models_prefix_closed

example (g : ExecGraph) :
    checkCandidateGraph .rlxUnsafe g = .undecidableModelRejected :=
  checkCandidate_rejects_rlx g

/-! ## Family T2: Canonical Robustness Laws `WM1`–`WM4`, `BUG1`–`BUG4`, `PSO` & `RC11` DRF -/

example : isWeakViolationBool .tso (sbGraph false false) = true :=
  bug1_tso_sb_unfenced_weak_allowed

example : modelConsistentBool .tso (sbGraph true true) = false :=
  wm1_tso_sb_dual_fence_robust

example : isWeakViolationBool .ra (mpGraph false true false) = true :=
  bug2_rlx_mp_stale_data_allowed

example : modelConsistentBool .rc11 (mpGraph true true false) = false :=
  wm2_rc11_mp_rel_acq_forbids_stale

example : isWeakViolationBool .ra (iriwGraph false) = true :=
  bug3_ra_iriw_allowed_despite_rel_acq

example : modelConsistentBool .rc11 (iriwGraph true) = false :=
  wm3_rc11_seqcst_forbids_iriw

example : Reach (relUnion (EdgeRel lbGraph.po) (EdgeRel lbGraph.rf)) 2 2 :=
  bug4_lb_has_po_rf_cycle

example : modelConsistentBool .rc11 lbGraph = false :=
  wm4_rc11_nta_forbids_lb

example : modelConsistentBool .pso (mpGraph false false true) = false :=
  pso_mp_sfence_forbids_weak

example : modelConsistentBool .rc11 dataRaceGraph = false :=
  rc11_data_race_rejected

/-! ## Family T3: `WM5a` Fence-Lattice Monotonicity & Minimal-Cut Optimality -/

example (ppo1 ppo2 ext : Nat → Nat → Prop)
    (hsub : ∀ x y, ppo1 x y → ppo2 x y)
    (hacyc2 : Acyclic (relUnion ppo2 ext)) :
    Acyclic (relUnion ppo1 ext) :=
  wm5a_fence_lattice_monotone hsub hacyc2

example (Exec : Type) (ConsWeak ConsStrong SC : Exec → Prop)
    (hmono : ∀ e, ConsStrong e → ConsWeak e)
    (hrob : IsSCRobust ConsWeak SC) :
    IsSCRobust ConsStrong SC :=
  wm5a_robustness_upward_closed hmono hrob

example :
    ∀ f1 f2 : Bool,
      modelConsistentBool .tso (sbGraph f1 f2) = false →
      sbFenceCost true true ≤ sbFenceCost f1 f2 :=
  sb_dual_fence_cost_minimal

/-! ## Family T4: O(Δ) Decremental `DRed` Bad-Cycle Retraction (`DRedCycleSoundness.lean`) -/

example (R D : Nat → Nat → Prop) (a b : Nat) :
    DRedMaintained R D a b ↔ Reach (relDiff R D) a b :=
  dred_equiv_full_tc

example (R D : Nat → Nat → Prop) (hAcyc : Acyclic (relDiff R D)) :
    ∀ x, ¬ DRedMaintained R D x x :=
  dred_zero_ghost_cycle hAcyc

example (R D : Nat → Nat → Prop) (x : Nat)
    (hAltCycle : Reach (relDiff R D) x x) :
    DRedMaintained R D x x :=
  dred_alt_cycle_preserved hAltCycle

/-! ## Family T5: `WM5b` Coarser `(RF, CO)` DPOR Quotient & `BUG5` Refutation -/

example (rf1 rf2 co1 co2 : Nat → Nat → Prop)
    (hrf : RelEq rf1 rf2) (hco : RelEq co1 co2) :
    RelEq (frRel rf1 co1) (frRel rf2 co2) :=
  wm5b_rf_co_preserves_fr hrf hco

example (po1 po2 rf1 rf2 co1 co2 : Nat → Nat → Prop)
    (hpo : RelEq po1 po2) (hrf : RelEq rf1 rf2) (hco : RelEq co1 co2) :
    Acyclic (scAbstractRel po1 rf1 co1) ↔ Acyclic (scAbstractRel po2 rf2 co2) :=
  wm5b_rf_co_preserves_sc_acyclic hpo hrf hco

example (m : ModelKind) (g1 g2 : ExecGraph)
    (heq : SameRFCOGraph g1 g2) :
    modelConsistentBool m g1 = modelConsistentBool m g2 ∧
    scConsistentBool g1 = scConsistentBool g2 ∧
    isWeakViolationBool m g1 = isWeakViolationBool m g2 :=
  wm5b_rf_co_preserves_kat_consistency m heq

example :
    bug5GraphA.rf = bug5GraphB.rf ∧
    matGet (deriveFrMat 4 (edgesToMat 4 bug5GraphA.rf) (edgesToMat 4 bug5GraphA.co)) 2 3 = true ∧
    matGet (deriveFrMat 4 (edgesToMat 4 bug5GraphB.rf) (edgesToMat 4 bug5GraphB.co)) 2 3 = false ∧
    scConsistentBool bug5GraphA = false ∧
    scConsistentBool bug5GraphB = true :=
  bug5_rf_only_overcoarsening_refutation

example : ¬ (∀ rf co1 co2 : Nat → Nat → Prop, RelEq (frRel rf co1) (frRel rf co2)) :=
  bug5_abstract_rf_only_does_not_determine_fr

/-! ## Family T6: Constructive Non-Vacuity Inhabitation & Golden-Vector Refinement -/

example :
    ∃ ppo1 ppo2 ext : Nat → Nat → Prop,
      (∀ x y, ppo1 x y → ppo2 x y) ∧
      Acyclic (relUnion ppo2 ext) ∧
      Acyclic (relUnion ppo1 ext) :=
  inhabitation_wm5a_monotone

example :
    ∃ gLive gDowngraded : ExecGraph,
      isWeakViolationBool .rc11 gLive = false ∧
      isWeakViolationBool .ra gLive = false ∧
      isWeakViolationBool .armv8Mca gLive = false ∧
      isWeakViolationBool .tso gLive = false ∧
      isWeakViolationBool .rc11 gDowngraded = true ∧
      isWeakViolationBool .ra gDowngraded = true :=
  inhabitation_keymend_handshake

example : verifyAllGoldenCases canonicalGoldenCases = true :=
  golden_vectors_all_pass

/-! ## Strict Exact Axiom Pinning (`⊆ {propext, Classical.choice, Quot.sound}`, `0 sorryAx`) -/

/-- info: 'WeakMemCert.reach_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.reach_mono

/-- info: 'WeakMemCert.acyclic_anti_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.acyclic_anti_mono

/-- info: 'WeakMemCert.six_canonical_models_prefix_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.six_canonical_models_prefix_closed

/-- info: 'WeakMemCert.checkCandidate_rejects_rlx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.checkCandidate_rejects_rlx

/-- info: 'WeakMemCert.bug1_tso_sb_unfenced_weak_allowed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug1_tso_sb_unfenced_weak_allowed

/-- info: 'WeakMemCert.wm1_tso_sb_dual_fence_robust' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm1_tso_sb_dual_fence_robust

/-- info: 'WeakMemCert.bug2_rlx_mp_stale_data_allowed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug2_rlx_mp_stale_data_allowed

/-- info: 'WeakMemCert.wm2_rc11_mp_rel_acq_forbids_stale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm2_rc11_mp_rel_acq_forbids_stale

/-- info: 'WeakMemCert.bug3_ra_iriw_allowed_despite_rel_acq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug3_ra_iriw_allowed_despite_rel_acq

/-- info: 'WeakMemCert.wm3_rc11_seqcst_forbids_iriw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm3_rc11_seqcst_forbids_iriw

/-- info: 'WeakMemCert.bug4_lb_has_po_rf_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug4_lb_has_po_rf_cycle

/-- info: 'WeakMemCert.wm4_rc11_nta_forbids_lb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm4_rc11_nta_forbids_lb

/-- info: 'WeakMemCert.pso_mp_sfence_forbids_weak' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.pso_mp_sfence_forbids_weak

/-- info: 'WeakMemCert.rc11_data_race_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.rc11_data_race_rejected

/-- info: 'WeakMemCert.wm5a_fence_lattice_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm5a_fence_lattice_monotone

/-- info: 'WeakMemCert.wm5a_robustness_upward_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm5a_robustness_upward_closed

/-- info: 'WeakMemCert.sb_dual_fence_cost_minimal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.sb_dual_fence_cost_minimal

/-- info: 'WeakMemCert.dred_equiv_full_tc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.dred_equiv_full_tc

/-- info: 'WeakMemCert.dred_zero_ghost_cycle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.dred_zero_ghost_cycle

/-- info: 'WeakMemCert.dred_alt_cycle_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.dred_alt_cycle_preserved

/-- info: 'WeakMemCert.wm5b_rf_co_preserves_fr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm5b_rf_co_preserves_fr

/-- info: 'WeakMemCert.wm5b_rf_co_preserves_sc_acyclic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm5b_rf_co_preserves_sc_acyclic

/-- info: 'WeakMemCert.wm5b_rf_co_preserves_kat_consistency' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.wm5b_rf_co_preserves_kat_consistency

/-- info: 'WeakMemCert.bug5_rf_only_overcoarsening_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug5_rf_only_overcoarsening_refutation

/-- info: 'WeakMemCert.bug5_abstract_rf_only_does_not_determine_fr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.bug5_abstract_rf_only_does_not_determine_fr

/-- info: 'WeakMemCert.inhabitation_wm5a_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.inhabitation_wm5a_monotone

/-- info: 'WeakMemCert.inhabitation_keymend_handshake' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.inhabitation_keymend_handshake

/-- info: 'WeakMemCert.golden_vectors_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms WeakMemCert.golden_vectors_all_pass

end WeakMemCert.Challenge
