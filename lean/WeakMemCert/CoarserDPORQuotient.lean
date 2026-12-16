/-
WeakMemCert v1.0.0 — Module 4: CoarserDPORQuotient.lean
Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

Formalizes Mazurkiewicz trace vs coarser (RF, CO) equivalence (arXiv:2611.18069),
proves WM5b (exact preservation of fr, eco, SC-acyclicity, and all 6 KAT models across
(RF, CO)-equivalent executions), and proves the constructive BUG5 refutation witness
showing RF-only over-coarsening drops co;fr cycles.
-/

import WeakMemCert.KATMemoryCore

namespace WeakMemCert

/-! ## WM5b: Exact (RF, CO) Quotient Soundness Theorems (0 axioms) -/

/-- Exact extensional equivalence of two binary relations. -/
def RelEq (R S : Rel) : Prop := ∀ x y, R x y ↔ S x y

/-- WM5b (fr Preservation): If two executions agree on (rf, co), their derived from-reads
    relation fr = (rf⁻¹ ; co) \ id is pointwise identical (0 axioms). -/
theorem wm5b_rf_co_preserves_fr {rf1 rf2 co1 co2 : Rel}
    (hrf : RelEq rf1 rf2) (hco : RelEq co1 co2) :
    RelEq (frRel rf1 co1) (frRel rf2 co2) := by
  intro r w2
  constructor
  · intro ⟨hne, w1, h1, h2⟩
    exact ⟨hne, w1, (hrf w1 r).mp h1, (hco w1 w2).mp h2⟩
  · intro ⟨hne, w1, h1, h2⟩
    exact ⟨hne, w1, (hrf w1 r).mpr h1, (hco w1 w2).mpr h2⟩

/-- Helper: RelEq lifts through Reach (0 axioms). -/
theorem reach_congr {R S : Rel} (heq : RelEq R S) : RelEq (Reach R) (Reach S) := by
  intro a b
  exact ⟨reach_mono (fun x y h => (heq x y).mp h), reach_mono (fun x y h => (heq x y).mpr h)⟩

/-- WM5b (eco Preservation): Identical (rf, co) implies identical eco = (rf ∪ co ∪ fr)⁺ (0 axioms). -/
theorem wm5b_rf_co_preserves_eco {rf1 rf2 co1 co2 : Rel}
    (hrf : RelEq rf1 rf2) (hco : RelEq co1 co2) :
    RelEq (ecoRel rf1 co1) (ecoRel rf2 co2) := by
  have hfr := wm5b_rf_co_preserves_fr hrf hco
  apply reach_congr
  intro x y
  constructor
  · intro h
    cases h with
    | inl h1 => exact Or.inl ((hrf x y).mp h1)
    | inr h2 =>
        cases h2 with
        | inl h3 => exact Or.inr (Or.inl ((hco x y).mp h3))
        | inr h4 => exact Or.inr (Or.inr ((hfr x y).mp h4))
  · intro h
    cases h with
    | inl h1 => exact Or.inl ((hrf x y).mpr h1)
    | inr h2 =>
        cases h2 with
        | inl h3 => exact Or.inr (Or.inl ((hco x y).mpr h3))
        | inr h4 => exact Or.inr (Or.inr ((hfr x y).mpr h4))

/-- Abstract SC relation on (po, rf, co). -/
def scAbstractRel (po rf co : Rel) : Rel :=
  relUnion po (relUnion rf (relUnion co (frRel rf co)))

/-- WM5b (SC-Acyclicity Preservation): Same (po, rf, co) implies identical SC consistency (0 axioms). -/
theorem wm5b_rf_co_preserves_sc_acyclic {po1 po2 rf1 rf2 co1 co2 : Rel}
    (hpo : RelEq po1 po2) (hrf : RelEq rf1 rf2) (hco : RelEq co1 co2) :
    Acyclic (scAbstractRel po1 rf1 co1) ↔ Acyclic (scAbstractRel po2 rf2 co2) := by
  have hfr := wm5b_rf_co_preserves_fr hrf hco
  have hSub12 : ∀ x y, scAbstractRel po1 rf1 co1 x y → scAbstractRel po2 rf2 co2 x y := by
    intro x y h
    cases h with
    | inl hp => exact Or.inl ((hpo x y).mp hp)
    | inr hr =>
        cases hr with
        | inl h1 => exact Or.inr (Or.inl ((hrf x y).mp h1))
        | inr hc =>
            cases hc with
            | inl h2 => exact Or.inr (Or.inr (Or.inl ((hco x y).mp h2)))
            | inr h3 => exact Or.inr (Or.inr (Or.inr ((hfr x y).mp h3)))
  have hSub21 : ∀ x y, scAbstractRel po2 rf2 co2 x y → scAbstractRel po1 rf1 co1 x y := by
    intro x y h
    cases h with
    | inl hp => exact Or.inl ((hpo x y).mpr hp)
    | inr hr =>
        cases hr with
        | inl h1 => exact Or.inr (Or.inl ((hrf x y).mpr h1))
        | inr hc =>
            cases hc with
            | inl h2 => exact Or.inr (Or.inr (Or.inl ((hco x y).mpr h2)))
            | inr h3 => exact Or.inr (Or.inr (Or.inr ((hfr x y).mpr h3)))
  exact ⟨acyclic_anti_mono hSub21, acyclic_anti_mono hSub12⟩

/-- Two finite execution graphs are (RF, CO)-quotient equivalent (for a fixed program's events/po/dep). -/
def SameRFCOGraph (g1 g2 : ExecGraph) : Prop :=
  g1.numEvents = g2.numEvents ∧
  g1.events = g2.events ∧
  g1.po = g2.po ∧
  g1.dep = g2.dep ∧
  g1.rf = g2.rf ∧
  g1.co = g2.co

/-- WM5b (All 6 KAT Models Preservation): (RF, CO)-equivalent finite execution graphs
    evaluate identically under EVERY KAT memory model (0 axioms). -/
theorem wm5b_rf_co_preserves_kat_consistency (m : ModelKind) {g1 g2 : ExecGraph}
    (heq : SameRFCOGraph g1 g2) :
    modelConsistentBool m g1 = modelConsistentBool m g2 ∧
    scConsistentBool g1 = scConsistentBool g2 ∧
    isWeakViolationBool m g1 = isWeakViolationBool m g2 := by
  cases g1 with
  | mk n1 ev1 po1 rf1 co1 dep1 =>
    cases g2 with
    | mk n2 ev2 po2 rf2 co2 dep2 =>
      rcases heq with ⟨hn, hev, hpo, hdep, hrf, hco⟩
      cases hn
      cases hev
      cases hpo
      cases hdep
      cases hrf
      cases hco
      exact ⟨rfl, rfl, rfl⟩

/-- Mazurkiewicz trace equivalence refines (RF, CO) equivalence: any finer trace equivalence
    that preserves (events, po, dep, rf, co) inherits exact KAT soundness (0 axioms). -/
theorem mazurkiewicz_refines_rf_co {MazEq : ExecGraph → ExecGraph → Prop}
    (hrefine : ∀ g1 g2, MazEq g1 g2 → SameRFCOGraph g1 g2)
    (m : ModelKind) {g1 g2 : ExecGraph} (hm : MazEq g1 g2) :
    isWeakViolationBool m g1 = isWeakViolationBool m g2 :=
  (wm5b_rf_co_preserves_kat_consistency m (hrefine g1 g2 hm)).2.2

/-! ## BUG5: Constructive Refutation of Unsound RF-Only Over-Coarsening -/

/-- Graph A: W0(x,1) -po-> R2(x)=1 (rf(W0,R2)), W1(x,2) on T2, with co(W0, W1) and po(W1, W0) reversed.
    Concretely: T1: W0(x,1); R2(x)=1 | T2: W1(x,2); R3(x)=2? Even simpler 2-thread coherence cycle:
    T1: 1=W0(x,1); 2=R2(x)=1; 3=W_y(y,1)
    T2: 4=R_y(y)=1; 5=W1(x,2)
    Wait: simpler! 3 events on loc x + 1 init write + 1 sync:
    Events:
      0 = InitW(x) (tid 0, loc 0)
      1 = W0(x, 1) (tid 1, loc 0, write, relaxed)
      2 = R2(x) = 1 (tid 2, loc 0, read, relaxed) -- reads from W0!
      3 = W1(x, 2) (tid 2, loc 0, write, relaxed) -- po: 3 -> 2 (W1 before R2 on T2!)
    WAIT: check (3 -po-> 2) with rf(1, 2):
    - Graph A has co = [(0,1), (0,3), (1,3)] (W0 <co W1):
        rf(1, 2) ∧ co(1, 3) => fr(2, 3)!
        Combined with po(3, 2) => 2-cycle 3 -po-> 2 -fr-> 3! SC-INCONSISTENT (coherence violation)!
    - Graph B has IDENTICAL rf = [(1, 2)], IDENTICAL po = [(3, 2)], ONLY FLIPPED co = [(0,3), (0,1), (3,1)] (W1 <co W0):
        rf(1, 2), and W0 is maximal in co => fr = []!
        po ∪ rf ∪ co ∪ fr = {0->3, 0->1, 3->1, 1->2, 3->2} => ACYCLIC! SC-CONSISTENT!
    BOTH graphs have 100% IDENTICAL rf, yet opposite fr and opposite SC-consistency! -/
def bug5GraphA : ExecGraph :=
  { numEvents := 4
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 1, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 2, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 2, loc := 0, kind := .write, order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 3, dst := 2 }]
    rf := [{ src := 1, dst := 2 }]
    co := [{ src := 0, dst := 1 }, { src := 0, dst := 3 }, { src := 1, dst := 3 }]
    dep := [] }

def bug5GraphB : ExecGraph :=
  { numEvents := 4
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 1, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 2, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 2, loc := 0, kind := .write, order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 3, dst := 2 }]
    rf := [{ src := 1, dst := 2 }]
    co := [{ src := 0, dst := 3 }, { src := 0, dst := 1 }, { src := 3, dst := 1 }]
    dep := [] }

/-- BUG5 Refutation: RF-only quotienting merges bug5GraphA and bug5GraphB (identical rf)
    despite opposite derived fr(2, 3) edges and opposite SC consistency (0 axioms). -/
theorem bug5_rf_only_overcoarsening_refutation :
    bug5GraphA.rf = bug5GraphB.rf ∧
    matGet (deriveFrMat 4 (edgesToMat 4 bug5GraphA.rf) (edgesToMat 4 bug5GraphA.co)) 2 3 = true ∧
    matGet (deriveFrMat 4 (edgesToMat 4 bug5GraphB.rf) (edgesToMat 4 bug5GraphB.co)) 2 3 = false ∧
    scConsistentBool bug5GraphA = false ∧
    scConsistentBool bug5GraphB = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Abstract refutation: RF equality alone does NOT imply fr equality (0 axioms). -/
theorem bug5_abstract_rf_only_does_not_determine_fr :
    ¬ (∀ rf co1 co2 : Rel, RelEq (frRel rf co1) (frRel rf co2)) := by
  intro hall
  let rf : Rel := fun w r => w = 1 ∧ r = 2
  let co1 : Rel := fun a b => a = 1 ∧ b = 3
  let co2 : Rel := fun _ _ => False
  have hne : (2 : Nat) ≠ 3 := fun h => by cases h
  have hfr1 : frRel rf co1 2 3 := ⟨hne, 1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have hfr2 : frRel rf co2 2 3 := (hall rf co1 co2 2 3).mp hfr1
  exact hfr2.2.elim (fun _ h => h.2)

end WeakMemCert
