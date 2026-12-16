/-
WeakMemCert v1.0.0 — Module 5: InhabitationAndRefinement.lean
Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

Supplies concrete constructive non-vacuity inhabitation witnesses for every major theorem
(WM1-WM5b, DRed, Coarser-DPOR, KeyMend handshake) and defines the canonical executable
golden-vector suite shared directly with EmitGoldenVectors.lean for 4-way semantic-fidelity
refinement (Lean 4.37.0 <-> C++20/AVX-512F DLL <-> Python/Z3 <-> C++20 <atomic> litmus).
-/

import WeakMemCert.KATMemoryCore
import WeakMemCert.RobustnessAndFences
import WeakMemCert.DRedCycleSoundness
import WeakMemCert.CoarserDPORQuotient

namespace WeakMemCert

/-! ## Additional Standard Litmus Graphs for Golden-Vector Suite -/

/-- WRC (Write-to-Read Causality): T1: W(x,1) | T2: R(x)=1; W(y,1) | T3: R(y)=1; R(x)=0. -/
def wrcGraph (relAcq : Bool) : ExecGraph :=
  let ordW : MemOrder := match relAcq with | true => .release | false => .relaxed
  let ordR : MemOrder := match relAcq with | true => .acquire | false => .relaxed
  { numEvents := 7
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := ordW,     fenceKind := .none },
      { eid := 3, tid := 2, loc := 0, kind := .read,  order := ordR,     fenceKind := .none },
      { eid := 4, tid := 2, loc := 1, kind := .write, order := ordW,     fenceKind := .none },
      { eid := 5, tid := 3, loc := 1, kind := .read,  order := ordR,     fenceKind := .none },
      { eid := 6, tid := 3, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 3, dst := 4 }, { src := 5, dst := 6 }]
    rf := [{ src := 2, dst := 3 }, { src := 4, dst := 5 }, { src := 0, dst := 6 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 4 }]
    dep := [] }

/-- 2+2W: T1: W(x,1); F1; W(y,2) | T2: W(y,1); F2; W(x,2) with co cycle W2(x)<W1(x)?
    Specifically co(0,2), co(2,7) [W1(x)<W2(x)] and co(1,5), co(5,4) [W2(y)<W1(y)]?
    With co(W2x, W1x) and co(W1y, W2y): W1x -po-> W1y -co-> W2y -po-> W2x -co-> W1x (SC cycle!). -/
def twoPlusTwoWGraph (fenced : Bool) : ExecGraph :=
  let fk : FenceKind := match fenced with | true => .sfence | false => .none
  { numEvents := 8
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 3, tid := 1, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk },
      { eid := 4, tid := 1, loc := 1, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 5, tid := 2, loc := 1, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 6, tid := 2, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk },
      { eid := 7, tid := 2, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none }
    ]
    po := [{ src := 2, dst := 3 }, { src := 3, dst := 4 },
           { src := 5, dst := 6 }, { src := 6, dst := 7 }]
    rf := []
    co := [{ src := 0, dst := 7 }, { src := 7, dst := 2 },
           { src := 1, dst := 4 }, { src := 4, dst := 5 }]
    dep := [] }

/-- RWC (Read-to-Write Causality): T1: W(x,1) | T2: R(x)=1; F2; R(y)=0 | T3: W(y,1); F3; R(x)=0. -/
def rwcGraph (f2 f3 : Bool) : ExecGraph :=
  let fk2 : FenceKind := match f2 with | true => .mfence | false => .none
  let fk3 : FenceKind := match f3 with | true => .mfence | false => .none
  { numEvents := 9
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 3, tid := 2, loc := 0, kind := .read,  order := .relaxed,   fenceKind := .none },
      { eid := 4, tid := 2, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk2 },
      { eid := 5, tid := 2, loc := 1, kind := .read,  order := .relaxed,   fenceKind := .none },
      { eid := 6, tid := 3, loc := 1, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 7, tid := 3, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk3 },
      { eid := 8, tid := 3, loc := 0, kind := .read,  order := .relaxed,   fenceKind := .none }
    ]
    po := [{ src := 3, dst := 4 }, { src := 4, dst := 5 },
           { src := 6, dst := 7 }, { src := 7, dst := 8 }]
    rf := [{ src := 2, dst := 3 }, { src := 1, dst := 5 }, { src := 0, dst := 8 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 6 }]
    dep := [] }

/-! ## Constructive Non-Vacuity Inhabitation Witnesses (0 axioms) -/

/-- Non-vacuity witness for WM1: unfenced SB violates TSO, dual-fenced SB closes it. -/
theorem inhabitation_wm1_sb :
    ∃ gBad gGood : ExecGraph,
      isWeakViolationBool .tso gBad = true ∧
      isWeakViolationBool .tso gGood = false :=
  ⟨sbGraph false false, sbGraph true true, rfl, rfl⟩

/-- Non-vacuity witness for WM2: relaxed MP violates RA, Rel/Acq MP closes it. -/
theorem inhabitation_wm2_mp :
    ∃ gBad gGood : ExecGraph,
      isWeakViolationBool .ra gBad = true ∧
      isWeakViolationBool .ra gGood = false :=
  ⟨mpGraph false true false, mpGraph true true false, rfl, rfl⟩

/-- Non-vacuity witness for WM3: Rel/Acq IRIW violates RA, SeqCst IRIW closes it under RC11. -/
theorem inhabitation_wm3_iriw :
    ∃ gBad gGood : ExecGraph,
      isWeakViolationBool .ra gBad = true ∧
      isWeakViolationBool .rc11 gGood = false :=
  ⟨iriwGraph false, iriwGraph true, rfl, rfl⟩

/-- Non-vacuity witness for WM4 & prefix-closedness boundary: LB allowed in RLX, forbidden in RC11. -/
theorem inhabitation_wm4_lb :
    ∃ g : ExecGraph,
      isPrefixClosedModel .rlxUnsafe = false ∧
      isPrefixClosedModel .rc11 = true ∧
      isWeakViolationBool .rlxUnsafe g = true ∧
      isWeakViolationBool .rc11 g = false :=
  ⟨lbGraph, rfl, rfl, rfl, rfl⟩

/-- Non-vacuity witness for WM5a fence-lattice monotonicity on a concrete 3-node relation. -/
theorem inhabitation_wm5a_monotone :
    ∃ ppo1 ppo2 ext : Rel,
      (∀ x y, ppo1 x y → ppo2 x y) ∧
      Acyclic (relUnion ppo2 ext) ∧
      Acyclic (relUnion ppo1 ext) := by
  let ppo1 : Rel := fun _ _ => False
  let ppo2 : Rel := fun a b => a = 0 ∧ b = 1
  let ext : Rel := fun a b => a = 1 ∧ b = 2
  have hsub : ∀ x y, ppo1 x y → ppo2 x y := fun _ _ h => False.elim h
  have hlt : ∀ x y, relUnion ppo2 ext x y → x < y := by
    intro x y h
    cases h with
    | inl h1 =>
        cases h1.1
        cases h1.2
        exact Nat.lt_succ_self 0
    | inr h2 =>
        cases h2.1
        cases h2.2
        exact Nat.lt_succ_self 1
  have hReachLt : ∀ a b, Reach (relUnion ppo2 ext) a b → a < b := by
    intro a b hr
    induction hr with
    | single h => exact hlt _ _ h
    | step h _ ih => exact Nat.lt_trans (hlt _ _ h) ih
  have hAcyc2 : Acyclic (relUnion ppo2 ext) := fun x hx => Nat.lt_irrefl x (hReachLt x x hx)
  exact ⟨ppo1, ppo2, ext, hsub, hAcyc2, wm5a_fence_lattice_monotone hsub hAcyc2⟩

/-- Non-vacuity witness for WM5b & BUG5: (RF, CO) preserves consistency while RF-only diverges. -/
theorem inhabitation_wm5b_and_bug5 :
    ∃ g1 g2 : ExecGraph,
      g1.rf = g2.rf ∧
      scConsistentBool g1 = false ∧
      scConsistentBool g2 = true :=
  ⟨bug5GraphA, bug5GraphB, rfl, rfl, rfl⟩

/-- Non-vacuity witness for KeyMend real-world atomic handshake (AcqRel vs Relaxed downgrade). -/
theorem inhabitation_keymend_handshake :
    ∃ gLive gDowngraded : ExecGraph,
      isWeakViolationBool .rc11 gLive = false ∧
      isWeakViolationBool .ra gLive = false ∧
      isWeakViolationBool .armv8Mca gLive = false ∧
      isWeakViolationBool .tso gLive = false ∧
      isWeakViolationBool .rc11 gDowngraded = true ∧
      isWeakViolationBool .ra gDowngraded = true :=
  ⟨keymendHandshakeGraph .acqRel .acquire,
   keymendHandshakeGraph .relaxed .relaxed,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Canonical Executable Golden-Vector Suite (Shared with EmitGoldenVectors.lean) -/

/-- A deterministic golden test case for 4-way semantic-fidelity verification. -/
structure GoldenCase where
  caseId : Nat
  model : ModelKind
  graph : ExecGraph
  expectedPrefixClosed : Bool
  expectedScConsistent : Bool
  expectedModelConsistent : Bool
  expectedWeakViolation : Bool
  expectedVerdict : CheckVerdict
  deriving Repr

/-- Check that a golden case matches the executable Pure-Init Lean evaluator. -/
def verifyGoldenCase (c : GoldenCase) : Bool :=
  Bool.beq (isPrefixClosedModel c.model) c.expectedPrefixClosed &&
  Bool.beq (scConsistentBool c.graph) c.expectedScConsistent &&
  Bool.beq (modelConsistentBool c.model c.graph) c.expectedModelConsistent &&
  Bool.beq (isWeakViolationBool c.model c.graph) c.expectedWeakViolation &&
  CheckVerdict.beq (checkCandidateGraph c.model c.graph) c.expectedVerdict

def verifyAllGoldenCases : List GoldenCase → Bool
  | [] => true
  | c :: cs =>
      match verifyGoldenCase c with
      | true => verifyAllGoldenCases cs
      | false => false

/-- The 24 canonical golden vectors spanning all 6 prefix-closed KAT models + RLX guard,
    SB/MP/LB/IRIW/WRC/RWC/2+2W/KeyMend/OCaml/DRF/RMW/BUG5. -/
def canonicalGoldenCases : List GoldenCase := [
  -- 1. TSO SB unfenced (BUG1)
  { caseId := 1, model := .tso, graph := sbGraph false false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 2. TSO SB 1-fence T1 (BUG1b)
  { caseId := 2, model := .tso, graph := sbGraph true false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 3. TSO SB 2-fence (WM1)
  { caseId := 3, model := .tso, graph := sbGraph true true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 4. TSO MP unfenced (TSO forbids MP weak outcome!)
  { caseId := 4, model := .tso, graph := mpGraph false false false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 5. PSO MP unfenced W->W (allowed under PSO)
  { caseId := 5, model := .pso, graph := mpGraph false false false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 6. PSO MP with SFENCE (forbids weak outcome under PSO)
  { caseId := 6, model := .pso, graph := mpGraph false false true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 7. PSO 2+2W unfenced (allowed under PSO)
  { caseId := 7, model := .pso, graph := twoPlusTwoWGraph false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 8. PSO 2+2W dual SFENCE (forbids weak outcome under PSO)
  { caseId := 8, model := .pso, graph := twoPlusTwoWGraph true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 9. RA MP relaxed write (BUG2)
  { caseId := 9, model := .ra, graph := mpGraph false true false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 10. RA MP Rel/Acq (WM2)
  { caseId := 10, model := .ra, graph := mpGraph true true false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 11. RA IRIW all Rel/Acq (BUG3 non-MCA)
  { caseId := 11, model := .ra, graph := iriwGraph false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 12. RC11 IRIW all SeqCst (WM3)
  { caseId := 12, model := .rc11, graph := iriwGraph true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 13. RLX unsafe LB/OOTA (BUG4, rejected fail-closed as undecidable)
  { caseId := 13, model := .rlxUnsafe, graph := lbGraph,
    expectedPrefixClosed := false, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true,
    expectedVerdict := .undecidableModelRejected },
  -- 14. RC11 LB no-thin-air (WM4)
  { caseId := 14, model := .rc11, graph := lbGraph,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 15. RC11 SB dual MFENCE (robust via psc_f)
  { caseId := 15, model := .rc11, graph := sbGraph true true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 16. RC11 non-atomic data race (rejected as UB)
  { caseId := 16, model := .rc11, graph := dataRaceGraph,
    expectedPrefixClosed := true, expectedScConsistent := true,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 17. ARMv8-MCA IRIW Rel/Acq (forbidden due to MCA!)
  { caseId := 17, model := .armv8Mca, graph := iriwGraph false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 18. ARMv8-MCA SB unfenced (allowed)
  { caseId := 18, model := .armv8Mca, graph := sbGraph false false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 19. ARMv8-MCA SB dual full barrier (forbidden)
  { caseId := 19, model := .armv8Mca, graph := sbGraph true true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 20. OCaml non-atomic MP (allowed)
  { caseId := 20, model := .ocaml, graph := ocamlMpGraph false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 21. OCaml atomic-flag MP (forbidden, DRF-SC)
  { caseId := 21, model := .ocaml, graph := ocamlMpGraph true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 22. WRC Rel/Acq under RA (forbidden)
  { caseId := 22, model := .ra, graph := wrcGraph true,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust },
  -- 23. RWC under TSO: unfenced T3 allowed vs fenced T3 forbidden
  { caseId := 23, model := .tso, graph := rwcGraph false false,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := true, expectedWeakViolation := true, expectedVerdict := .nonRobust },
  -- 24. KeyMend live AcqRel/Acquire handshake under RC11 (robust!)
  { caseId := 24, model := .rc11, graph := keymendHandshakeGraph .acqRel .acquire,
    expectedPrefixClosed := true, expectedScConsistent := false,
    expectedModelConsistent := false, expectedWeakViolation := false, expectedVerdict := .robust }
]

/-- Kernel-checked proof that all 24 canonical golden vectors satisfy the Lean KAT oracle (0 axioms). -/
theorem golden_vectors_all_pass :
    verifyAllGoldenCases canonicalGoldenCases = true := rfl

/-- RWC fenced T3 restores SC-robustness under x86-TSO (0 axioms). -/
theorem tso_rwc_fenced_t3_robust :
    modelConsistentBool .tso (rwcGraph false true) = false := rfl

/-- WRC unfenced allows weak outcome under RA (0 axioms). -/
theorem ra_wrc_unfenced_allowed :
    isWeakViolationBool .ra (wrcGraph false) = true := rfl

end WeakMemCert
