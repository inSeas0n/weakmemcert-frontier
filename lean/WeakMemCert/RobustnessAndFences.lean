/-
WeakMemCert v1.0.0 — Module 2: RobustnessAndFences.lean
Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

Formalizes SC-robustness, WM1 (TSO SB dual-fence + BUG1/BUG1b), WM2 (RA/RC11 MP closing BUG2),
WM3 (RC11 SeqCst IRIW closing BUG3), WM4 (RC11 no-thin-air closing LB/OOTA BUG4),
PSO W->W store-store fencing, RC11 non-atomic DRF rejection, Acquire-only RMW refusal,
and WM5a (fence-lattice monotonicity & minimal-cut optimality).
-/

import WeakMemCert.KATMemoryCore

namespace WeakMemCert

/-! ## Canonical Litmus & Concurrency Execution Graphs (Explicit InitW tid=0) -/

/-- Store-Buffering (SB) weak outcome (r1=0, r2=0) with configurable MFENCE slots f1, f2. -/
def sbGraph (f1 f2 : Bool) : ExecGraph :=
  let fk1 : FenceKind := match f1 with | true => .mfence | false => .none
  let fk2 : FenceKind := match f2 with | true => .mfence | false => .none
  { numEvents := 8
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 1, loc := 1, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 4, tid := 2, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 5, tid := 2, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 6, tid := 1, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk1 },
      { eid := 7, tid := 2, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk2 }
    ]
    po := [{ src := 2, dst := 6 }, { src := 6, dst := 3 },
           { src := 4, dst := 7 }, { src := 7, dst := 5 }]
    rf := [{ src := 1, dst := 3 }, { src := 0, dst := 5 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 4 }]
    dep := [] }

/-- Message-Passing (MP) weak outcome (flag=1, data=0) with configurable Rel/Acq & SFENCE. -/
def mpGraph (isRel isAcq withSfence : Bool) : ExecGraph :=
  let ordW : MemOrder := match isRel with | true => .release | false => .relaxed
  let ordR : MemOrder := match isAcq with | true => .acquire | false => .relaxed
  let fk : FenceKind := match withSfence with | true => .sfence | false => .none
  { numEvents := 7
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 1, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := fk },
      { eid := 4, tid := 1, loc := 1, kind := .write, order := ordW, fenceKind := .none },
      { eid := 5, tid := 2, loc := 1, kind := .read,  order := ordR, fenceKind := .none },
      { eid := 6, tid := 2, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 2, dst := 3 }, { src := 3, dst := 4 }, { src := 5, dst := 6 }]
    rf := [{ src := 4, dst := 5 }, { src := 0, dst := 6 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 4 }]
    dep := [] }

/-- Independent Reads of Independent Writes (IRIW) weak outcome with Rel/Acq vs SeqCst. -/
def iriwGraph (allSc : Bool) : ExecGraph :=
  let ordW : MemOrder := match allSc with | true => .seqCst | false => .release
  let ordR : MemOrder := match allSc with | true => .seqCst | false => .acquire
  { numEvents := 8
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := ordW, fenceKind := .none },
      { eid := 3, tid := 2, loc := 1, kind := .write, order := ordW, fenceKind := .none },
      { eid := 4, tid := 3, loc := 0, kind := .read,  order := ordR, fenceKind := .none },
      { eid := 5, tid := 3, loc := 1, kind := .read,  order := ordR, fenceKind := .none },
      { eid := 6, tid := 4, loc := 1, kind := .read,  order := ordR, fenceKind := .none },
      { eid := 7, tid := 4, loc := 0, kind := .read,  order := ordR, fenceKind := .none }
    ]
    po := [{ src := 4, dst := 5 }, { src := 6, dst := 7 }]
    rf := [{ src := 2, dst := 4 }, { src := 1, dst := 5 },
           { src := 3, dst := 6 }, { src := 0, dst := 7 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 3 }]
    dep := [] }

/-- Load-Buffering (LB) / Out-Of-Thin-Air (OOTA) cycle graph (r1=1, r2=1). -/
def lbGraph : ExecGraph :=
  { numEvents := 6
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 1, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 4, tid := 2, loc := 1, kind := .read,  order := .relaxed, fenceKind := .none },
      { eid := 5, tid := 2, loc := 0, kind := .write, order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 2, dst := 3 }, { src := 4, dst := 5 }]
    rf := [{ src := 5, dst := 2 }, { src := 3, dst := 4 }]
    co := [{ src := 0, dst := 5 }, { src := 1, dst := 3 }]
    dep := [] }

/-- Non-atomic concurrent write-read data race (RC11 UB). -/
def dataRaceGraph : ExecGraph :=
  { numEvents := 3
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed,   fenceKind := .none },
      { eid := 1, tid := 1, loc := 0, kind := .write, order := .nonAtomic, fenceKind := .none },
      { eid := 2, tid := 2, loc := 0, kind := .read,  order := .nonAtomic, fenceKind := .none }
    ]
    po := []
    rf := [{ src := 0, dst := 2 }]
    co := [{ src := 0, dst := 1 }]
    dep := [] }

/-- KeyMend clipboard-restore generation handshake (AcqRel/Acquire vs Acquire-only/Relaxed). -/
def keymendHandshakeGraph (rmwOrd readOrd : MemOrder) : ExecGraph :=
  { numEvents := 6
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .relaxed, fenceKind := .none },
      { eid := 3, tid := 1, loc := 1, kind := .rmw,   order := rmwOrd,   fenceKind := .none },
      { eid := 4, tid := 2, loc := 1, kind := .read,  order := readOrd,  fenceKind := .none },
      { eid := 5, tid := 2, loc := 0, kind := .read,  order := .relaxed, fenceKind := .none }
    ]
    po := [{ src := 2, dst := 3 }, { src := 4, dst := 5 }]
    rf := [{ src := 3, dst := 4 }, { src := 0, dst := 5 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 3 }]
    dep := [] }

/-- OCaml 5 atomic vs non-atomic Message-Passing graph. -/
def ocamlMpGraph (flagAtomic : Bool) : ExecGraph :=
  let ordFlag : MemOrder := match flagAtomic with | true => .seqCst | false => .nonAtomic
  { numEvents := 6
    events := [
      { eid := 0, tid := 0, loc := 0, kind := .write, order := .nonAtomic, fenceKind := .none },
      { eid := 1, tid := 0, loc := 1, kind := .write, order := .nonAtomic, fenceKind := .none },
      { eid := 2, tid := 1, loc := 0, kind := .write, order := .nonAtomic, fenceKind := .none },
      { eid := 3, tid := 1, loc := 1, kind := .write, order := ordFlag,    fenceKind := .none },
      { eid := 4, tid := 2, loc := 1, kind := .read,  order := ordFlag,    fenceKind := .none },
      { eid := 5, tid := 2, loc := 0, kind := .read,  order := .nonAtomic, fenceKind := .none }
    ]
    po := [{ src := 2, dst := 3 }, { src := 4, dst := 5 }]
    rf := [{ src := 3, dst := 4 }, { src := 0, dst := 5 }]
    co := [{ src := 0, dst := 2 }, { src := 1, dst := 3 }]
    dep := [] }

/-! ## Concrete KAT Model Laws (WM1-WM4, BUG1-BUG4, PSO, DRF, RMW, OCaml) -/

/-- BUG1: Unfenced SB weak outcome violates SC under x86-TSO. -/
theorem bug1_tso_sb_unfenced_weak_allowed :
    isWeakViolationBool .tso (sbGraph false false) = true := rfl

/-- BUG1b: Single-fence SB still violates SC under x86-TSO. -/
theorem bug1b_tso_sb_single_fence_still_violates :
    isWeakViolationBool .tso (sbGraph true false) = true := rfl

/-- BUG1b symmetric: Single fence on T2 only also violates SC under x86-TSO. -/
theorem bug1b_tso_sb_single_fence_t2_still_violates :
    isWeakViolationBool .tso (sbGraph false true) = true := rfl

/-- WM1: Dual-MFENCE SB forbids the weak outcome under x86-TSO (restores SC-robustness). -/
theorem wm1_tso_sb_dual_fence_robust :
    modelConsistentBool .tso (sbGraph true true) = false := rfl

/-- WM1 verdict check: Dual-MFENCE SB yields `.robust` under fail-closed checker. -/
theorem wm1_tso_sb_dual_fence_verdict :
    checkCandidateGraph .tso (sbGraph true true) = .robust := rfl

/-- BUG2: Relaxed write on MP flag allows stale-data read under RA. -/
theorem bug2_rlx_mp_stale_data_allowed :
    isWeakViolationBool .ra (mpGraph false true false) = true := rfl

/-- WM2 (RA): Release/Acquire MP forbids stale-data weak outcome under RA. -/
theorem wm2_ra_mp_rel_acq_forbids_stale :
    modelConsistentBool .ra (mpGraph true true false) = false := rfl

/-- WM2 (RC11): Release/Acquire MP forbids stale-data weak outcome under RC11. -/
theorem wm2_rc11_mp_rel_acq_forbids_stale :
    modelConsistentBool .rc11 (mpGraph true true false) = false := rfl

/-- WM2 (ARMv8-MCA): Release/Acquire MP forbids stale-data weak outcome under ARMv8-MCA. -/
theorem wm2_armv8_mp_rel_acq_forbids_stale :
    modelConsistentBool .armv8Mca (mpGraph true true false) = false := rfl

/-- BUG3: RA allows non-MCA IRIW even when every access is Release/Acquire. -/
theorem bug3_ra_iriw_allowed_despite_rel_acq :
    isWeakViolationBool .ra (iriwGraph false) = true := rfl

/-- WM3: RC11 SeqCst total order forbids IRIW. -/
theorem wm3_rc11_seqcst_forbids_iriw :
    modelConsistentBool .rc11 (iriwGraph true) = false := rfl

/-- ARMv8-MCA multi-copy atomicity forbids Rel/Acq IRIW without SeqCst. -/
theorem armv8_mca_rel_acq_forbids_iriw :
    modelConsistentBool .armv8Mca (iriwGraph false) = false := rfl

/-- BUG4: Non-prefix-closed pure RLX permits LB/OOTA cycle. -/
theorem bug4_rlx_lb_oota_allowed :
    isWeakViolationBool .rlxUnsafe lbGraph = true := rfl

/-- BUG4 constructive cycle witness: LB has a 4-cycle 2->3->4->5->2 in po ∪ rf. -/
theorem bug4_lb_has_po_rf_cycle :
    Reach (relUnion (EdgeRel lbGraph.po) (EdgeRel lbGraph.rf)) 2 2 :=
  Reach.step (Or.inl EdgeRel.head)
    (Reach.step (Or.inr (EdgeRel.tail EdgeRel.head))
      (Reach.step (Or.inl (EdgeRel.tail EdgeRel.head))
        (Reach.single (Or.inr EdgeRel.head))))

/-- WM4: RC11 no-thin-air (acyclic(po ∪ rf)) forbids LB/OOTA. -/
theorem wm4_rc11_nta_forbids_lb :
    modelConsistentBool .rc11 lbGraph = false := rfl

/-- PSO W->W store-store reordering: unfenced MP is allowed under PSO. -/
theorem pso_mp_unfenced_ww_allowed :
    isWeakViolationBool .pso (mpGraph false false false) = true := rfl

/-- PSO SFENCE between W(data) and W(flag) forbids MP weak outcome. -/
theorem pso_mp_sfence_forbids_weak :
    modelConsistentBool .pso (mpGraph false false true) = false := rfl

/-- RC11 fail-closed DRF: non-atomic write-read race is rejected under RC11. -/
theorem rc11_data_race_rejected :
    modelConsistentBool .rc11 dataRaceGraph = false := rfl

/-- Partial Acquire-only RMW lacks Release synchronization (allows stale data under RA). -/
theorem acq_only_rmw_no_release_sync :
    isWeakViolationBool .ra (keymendHandshakeGraph .acquire .acquire) = true := rfl

/-- KeyMend AcqRel RMW + Acquire load is SC-robust across TSO, RA, RC11, ARMv8-MCA. -/
theorem keymend_acqrel_robust_all_models :
    modelConsistentBool .tso (keymendHandshakeGraph .acqRel .acquire) = false ∧
    modelConsistentBool .ra (keymendHandshakeGraph .acqRel .acquire) = false ∧
    modelConsistentBool .rc11 (keymendHandshakeGraph .acqRel .acquire) = false ∧
    modelConsistentBool .armv8Mca (keymendHandshakeGraph .acqRel .acquire) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- OCaml 5: non-atomic MP allows stale read, while atomic flag restores SC-robustness. -/
theorem ocaml_mp_atomic_flag_restores_sc :
    isWeakViolationBool .ocaml (ocamlMpGraph false) = true ∧
    modelConsistentBool .ocaml (ocamlMpGraph true) = false :=
  ⟨rfl, rfl⟩

/-! ## WM5a: Universal Fence-Lattice Monotonicity & Minimal-Cut Optimality (0 axioms) -/

/-- WM5a (Core Relation Form): Strengthening ppo shrinks consistent executions. -/
theorem wm5a_fence_lattice_monotone {ppo1 ppo2 ext : Rel}
    (hsub : ∀ x y, ppo1 x y → ppo2 x y)
    (hacyc2 : Acyclic (relUnion ppo2 ext)) :
    Acyclic (relUnion ppo1 ext) :=
  acyclic_anti_mono (relUnion_mono_left hsub) hacyc2

/-- Abstract SC-robustness of a program's execution family under model predicate M. -/
def IsSCRobust {Exec : Type} (Consistent SC : Exec → Prop) : Prop :=
  ∀ e, Consistent e → SC e

/-- WM5a (Upward-Closedness): Strengthening fences preserves SC-robustness universally. -/
theorem wm5a_robustness_upward_closed {Exec : Type}
    {ConsWeak ConsStrong SC : Exec → Prop}
    (hmono : ∀ e, ConsStrong e → ConsWeak e)
    (hrob : IsSCRobust ConsWeak SC) :
    IsSCRobust ConsStrong SC :=
  fun e hs => hrob e (hmono e hs)

/-- Abstract hitting-set optimality over weak-cycle cut-sets. -/
def HitsAllCycles {Fence Cut : Type} (hits : Fence → Cut → Prop)
    (cycles : Cut → Prop) (f : Fence) : Prop :=
  ∀ c, cycles c → hits f c

/-- WM5a (Minimal-Cut Optimality): Any cost-optimal hitting set over bad cycles
    cannot be beaten by a strictly cheaper fence assignment that closes all cycles. -/
theorem wm5a_minimal_cut_optimality {Fence Cut : Type}
    (cost : Fence → Nat) (hits : Fence → Cut → Prop) (cycles : Cut → Prop)
    (fStar : Fence)
    (hopt : ∀ f, HitsAllCycles hits cycles f → cost fStar ≤ cost f)
    (fAlt : Fence) (hAlt : HitsAllCycles hits cycles fAlt) :
    cost fStar ≤ cost fAlt :=
  hopt fAlt hAlt

/-- Exact cost-minimality witness for SB under TSO: cost 2 (f1=true, f2=true) is optimal
    because every assignment with cost < 2 leaves a weak SC violation. -/
def sbFenceCost (f1 f2 : Bool) : Nat :=
  (match f1 with | true => 1 | false => 0) + (match f2 with | true => 1 | false => 0)

theorem sb_dual_fence_cost_minimal :
    ∀ f1 f2 : Bool,
      modelConsistentBool .tso (sbGraph f1 f2) = false →
      sbFenceCost true true ≤ sbFenceCost f1 f2 := by
  intro f1 f2 h
  cases f1 with
  | false =>
      cases f2 with
      | false => exact Bool.noConfusion h
      | true => exact Bool.noConfusion h
  | true =>
      cases f2 with
      | false => exact Bool.noConfusion h
      | true => exact Nat.le_refl 2

end WeakMemCert
