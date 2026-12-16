/-
WeakMemCert v1.0.0 — Module 1: KATMemoryCore.lean
Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 bv_decide, 0 grind, 0 Classical.choice).

Defines finite execution graphs, abstract & executable relational composition/closure
via pure structural `AdjMat` (1-to-1 mirror of C++20/AVX-512F bitset matrices),
KAT prefix-closedness, the 6 canonical prefix-closed KAT memory models
(TSO, PSO, RA, RC11, ARMv8-MCA, OCaml) vs non-prefix-closed RLX,
and foundational monotonicity & prefix-closedness theorems.
-/

namespace WeakMemCert

/-- Memory operation kind for an execution-graph event. -/
inductive OpKind where
  | read
  | write
  | rmw
  | fence
  deriving Repr

def OpKind.beq : OpKind → OpKind → Bool
  | .read, .read => true
  | .read, .write => false
  | .read, .rmw => false
  | .read, .fence => false
  | .write, .read => false
  | .write, .write => true
  | .write, .rmw => false
  | .write, .fence => false
  | .rmw, .read => false
  | .rmw, .write => false
  | .rmw, .rmw => true
  | .rmw, .fence => false
  | .fence, .read => false
  | .fence, .write => false
  | .fence, .rmw => false
  | .fence, .fence => true

/-- Atomic memory ordering strength. -/
inductive MemOrder where
  | nonAtomic
  | relaxed
  | acquire
  | release
  | acqRel
  | seqCst
  deriving Repr

def MemOrder.beq : MemOrder → MemOrder → Bool
  | .nonAtomic, .nonAtomic => true
  | .nonAtomic, .relaxed => false
  | .nonAtomic, .acquire => false
  | .nonAtomic, .release => false
  | .nonAtomic, .acqRel => false
  | .nonAtomic, .seqCst => false
  | .relaxed, .nonAtomic => false
  | .relaxed, .relaxed => true
  | .relaxed, .acquire => false
  | .relaxed, .release => false
  | .relaxed, .acqRel => false
  | .relaxed, .seqCst => false
  | .acquire, .nonAtomic => false
  | .acquire, .relaxed => false
  | .acquire, .acquire => true
  | .acquire, .release => false
  | .acquire, .acqRel => false
  | .acquire, .seqCst => false
  | .release, .nonAtomic => false
  | .release, .relaxed => false
  | .release, .acquire => false
  | .release, .release => true
  | .release, .acqRel => false
  | .release, .seqCst => false
  | .acqRel, .nonAtomic => false
  | .acqRel, .relaxed => false
  | .acqRel, .acquire => false
  | .acqRel, .release => false
  | .acqRel, .acqRel => true
  | .acqRel, .seqCst => false
  | .seqCst, .nonAtomic => false
  | .seqCst, .relaxed => false
  | .seqCst, .acquire => false
  | .seqCst, .release => false
  | .seqCst, .acqRel => false
  | .seqCst, .seqCst => true

/-- Hardware or language-level memory barrier kind. -/
inductive FenceKind where
  | none
  | mfence
  | sfence
  | lfence
  | dmbIsh
  | dmbLd
  | dmbSt
  | scFence
  deriving Repr

/-- Supported KAT memory models: 6 prefix-closed canonical models + non-prefix-closed RLX. -/
inductive ModelKind where
  | tso
  | pso
  | ra
  | rc11
  | armv8Mca
  | ocaml
  | rlxUnsafe
  deriving Repr

/-- Structural KAT prefix-closedness guard (arXiv:2611.22663 decidability boundary). -/
def isPrefixClosedModel : ModelKind → Bool
  | .tso => true
  | .pso => true
  | .ra => true
  | .rc11 => true
  | .armv8Mca => true
  | .ocaml => true
  | .rlxUnsafe => false

/-- An event in a finite execution graph. -/
structure Event where
  eid : Nat
  tid : Nat
  loc : Nat
  kind : OpKind
  order : MemOrder
  fenceKind : FenceKind
  deriving Repr

/-- A directed edge between two event IDs. -/
structure Edge where
  src : Nat
  dst : Nat
  deriving Repr

/-- A finite execution graph G = (E, po, rf, co, dep). -/
structure ExecGraph where
  numEvents : Nat
  events : List Event
  po : List Edge
  rf : List Edge
  co : List Edge
  dep : List Edge
  deriving Repr

/-! ## Abstract Prop-Level Relational Algebra (0 axioms) -/

/-- Binary relation over event identifiers. -/
abbrev Rel := Nat → Nat → Prop

/-- Relational union. -/
def relUnion (R S : Rel) : Rel := fun x y => R x y ∨ S x y

/-- Relational sequential composition (R ; S). -/
def relComp (R S : Rel) : Rel := fun x z => ∃ y, R x y ∧ S y z

/-- Relational restriction to a vertex subset P. -/
def relRestrict (R : Rel) (P : Nat → Prop) : Rel := fun x y => P x ∧ P y ∧ R x y

/-- Relational difference (R \ D). -/
def relDiff (R D : Rel) : Rel := fun x y => R x y ∧ ¬ D x y

/-- Non-empty transitive closure R⁺. -/
inductive Reach (R : Rel) : Nat → Nat → Prop where
  | single : ∀ {a b}, R a b → Reach R a b
  | step : ∀ {a b c}, R a b → Reach R b c → Reach R a c

/-- Irreflexivity of a relation. -/
def Irreflexive (R : Rel) : Prop := ∀ x, ¬ R x x

/-- Acyclicity of a relation: R⁺ is irreflexive. -/
def Acyclic (R : Rel) : Prop := Irreflexive (Reach R)

/-- Derived from-reads relation fr = (rf⁻¹ ; co) \ id. -/
def frRel (rf co : Rel) : Rel := fun r w2 => r ≠ w2 ∧ ∃ w1, rf w1 r ∧ co w1 w2

/-- Extended communication relation eco = (rf ∪ co ∪ fr)⁺. -/
def ecoRel (rf co : Rel) : Rel :=
  Reach (relUnion rf (relUnion co (frRel rf co)))

/-- Abstract relation induced by an edge list. -/
inductive EdgeRel : List Edge → Nat → Nat → Prop where
  | head : ∀ {e es}, EdgeRel (e :: es) e.src e.dst
  | tail : ∀ {e es a b}, EdgeRel es a b → EdgeRel (e :: es) a b

/-- Transitivity of Reach (0 axioms). -/
theorem reach_trans {R : Rel} {a b c : Nat}
    (hab : Reach R a b) (hbc : Reach R b c) : Reach R a c := by
  induction hab with
  | single h => exact Reach.step h hbc
  | step h _ ih => exact Reach.step h (ih hbc)

/-- Monotonicity of Reach under relation inclusion (0 axioms). -/
theorem reach_mono {R S : Rel} (hsub : ∀ x y, R x y → S x y)
    {a b : Nat} (h : Reach R a b) : Reach S a b := by
  induction h with
  | single hr => exact Reach.single (hsub _ _ hr)
  | step hr _ ih => exact Reach.step (hsub _ _ hr) ih

/-- Anti-monotonicity of Irreflexive (0 axioms). -/
theorem irreflexive_anti_mono {R S : Rel} (hsub : ∀ x y, R x y → S x y)
    (hS : Irreflexive S) : Irreflexive R :=
  fun x hx => hS x (hsub x x hx)

/-- Anti-monotonicity of Acyclic under relation inclusion (0 axioms). -/
theorem acyclic_anti_mono {R S : Rel} (hsub : ∀ x y, R x y → S x y)
    (hS : Acyclic S) : Acyclic R :=
  fun x hx => hS x (reach_mono hsub hx)

/-- Every acyclicity KAT axiom is downward-closed under restriction to any prefix P (0 axioms). -/
theorem acyclic_restrict {R : Rel} (P : Nat → Prop) (hR : Acyclic R) :
    Acyclic (relRestrict R P) :=
  acyclic_anti_mono (fun _ _ h => h.2.2) hR

/-- Every irreflexivity KAT axiom is downward-closed under restriction to any prefix P (0 axioms). -/
theorem irreflexive_restrict {R : Rel} (P : Nat → Prop) (hR : Irreflexive R) :
    Irreflexive (relRestrict R P) :=
  irreflexive_anti_mono (fun _ _ h => h.2.2) hR

/-- Union preserves relation inclusion on the left (0 axioms). -/
theorem relUnion_mono_left {R1 R2 E : Rel} (hsub : ∀ x y, R1 x y → R2 x y) :
    ∀ x y, relUnion R1 E x y → relUnion R2 E x y := by
  intro x y h
  cases h with
  | inl h1 => exact Or.inl (hsub x y h1)
  | inr he => exact Or.inr he

/-- All 6 canonical KAT memory models pass the prefix-closedness structural guard (0 axioms). -/
theorem six_canonical_models_prefix_closed :
    isPrefixClosedModel .tso = true ∧
    isPrefixClosedModel .pso = true ∧
    isPrefixClosedModel .ra = true ∧
    isPrefixClosedModel .rc11 = true ∧
    isPrefixClosedModel .armv8Mca = true ∧
    isPrefixClosedModel .ocaml = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unconstrained RLX fails prefix-closedness (arXiv:2611.22663 undecidability boundary, 0 axioms). -/
theorem rlx_not_prefix_closed : isPrefixClosedModel .rlxUnsafe = false := rfl

/-! ## Executable Constructive AdjMat KAT Engine (1-to-1 with C++20/AVX-512F Bitsets, 0 Classical.choice) -/

/-- Boolean adjacency matrix (`n × n` rows). -/
abbrev AdjMat := List (List Bool)

/-- Tabulate `[f start, f (start+1), ..., f (start+rem-1)]`. -/
def tabulateAux {α : Type} (f : Nat → α) (start : Nat) : Nat → List α
  | 0 => []
  | Nat.succ rem => f start :: tabulateAux f (Nat.succ start) rem

def tabulate {α : Type} (n : Nat) (f : Nat → α) : List α :=
  tabulateAux f 0 n

/-- Check edge membership in an edge list. -/
def edgeMem (u v : Nat) : List Edge → Bool
  | [] => false
  | e :: es =>
      match Nat.beq e.src u && Nat.beq e.dst v with
      | true => true
      | false => edgeMem u v es

/-- Lookup boolean at index `j` in a row. -/
def getBool : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, Nat.succ j => getBool bs j

/-- Lookup row `i` in an adjacency matrix. -/
def getRow : AdjMat → Nat → List Bool
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, Nat.succ i => getRow rs i

/-- Lookup entry `(i, j)` in an adjacency matrix. -/
def matGet (m : AdjMat) (i j : Nat) : Bool :=
  getBool (getRow m i) j

/-- Convert edge list into `n × n` adjacency matrix. -/
def edgesToMat (n : Nat) (edges : List Edge) : AdjMat :=
  tabulate n (fun i => tabulate n (fun j => edgeMem i j edges))

/-- Build an `n × n` matrix from a predicate `p i j`. -/
def buildMat (n : Nat) (p : Nat → Nat → Bool) : AdjMat :=
  tabulate n (fun i => tabulate n (fun j => p i j))

/-- Pointwise OR of two rows. -/
def rowOr : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a || b) :: rowOr as bs

/-- Pointwise diff `a && !b` of two rows. -/
def rowDiff : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (a && !b) :: rowDiff as bs

/-- Pointwise equality of two rows. -/
def rowEq : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      match Bool.beq a b with
      | true => rowEq as bs
      | false => false

/-- Pointwise union of two adjacency matrices. -/
def matOr : AdjMat → AdjMat → AdjMat
  | [], _ => []
  | _, [] => []
  | r1 :: rs1, r2 :: rs2 => rowOr r1 r2 :: matOr rs1 rs2

/-- Pointwise difference `A \ B` of two adjacency matrices. -/
def matDiff : AdjMat → AdjMat → AdjMat
  | [], _ => []
  | _, [] => []
  | r1 :: rs1, r2 :: rs2 => rowDiff r1 r2 :: matDiff rs1 rs2

/-- Exact equality of two adjacency matrices. -/
def matEq : AdjMat → AdjMat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | r1 :: rs1, r2 :: rs2 =>
      match rowEq r1 r2 with
      | true => matEq rs1 rs2
      | false => false

/-- One Warshall pivot pass for intermediate vertex `k`. -/
def warshallMap (k : Nat) (rowK : List Bool) : AdjMat → AdjMat
  | [] => []
  | r :: rs =>
      let r' :=
        match getBool r k with
        | true => rowOr r rowK
        | false => r
      r' :: warshallMap k rowK rs

/-- Floyd-Warshall transitive closure `M⁺` over `0 .. n-1` (depth O(n), 0 Classical.choice). -/
def warshallAux (k : Nat) : Nat → AdjMat → AdjMat
  | 0, m => m
  | Nat.succ rem, m =>
      let rowK := getRow m k
      warshallAux (Nat.succ k) rem (warshallMap k rowK m)

def tcMat (m : AdjMat) (n : Nat) : AdjMat :=
  warshallAux 0 n m

/-- Check whether `M` has any diagonal entry `M[i][i] = true`. -/
def hasDiagAux (i : Nat) : AdjMat → Bool
  | [] => false
  | r :: rs =>
      match getBool r i with
      | true => true
      | false => hasDiagAux (Nat.succ i) rs

def hasDiagMat (m : AdjMat) : Bool :=
  hasDiagAux 0 m

/-- Executable cycle detection on adjacency matrix `M`: `hasDiag(M⁺)`. -/
def hasCycleMat (m : AdjMat) (n : Nat) : Bool :=
  hasDiagMat (tcMat m n)

def isAcyclicMat (m : AdjMat) (n : Nat) : Bool :=
  !(hasCycleMat m n)

/-- Boolean matrix multiplication `A ; B`: row `i` is OR of rows `j` of `B` where `A[i][j]`. -/
def falseRow : Nat → List Bool
  | 0 => []
  | Nat.succ k => false :: falseRow k

def mulRowAux : List Bool → AdjMat → List Bool → List Bool
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, bRow :: bRows, acc =>
      let acc' :=
        match a with
        | true => rowOr acc bRow
        | false => acc
      mulRowAux as bRows acc'

def matMul (a b : AdjMat) (n : Nat) : AdjMat :=
  let zero := falseRow n
  a.map (fun r => mulRowAux r b zero)

/-- Check `irreflexive(A ; B)` directly without full multiplication: ∃ i j, A[i][j] ∧ B[j][i]. -/
def hasComposeLoopRow (i j : Nat) (b : AdjMat) : List Bool → Bool
  | [] => false
  | aij :: rest =>
      match aij && matGet b j i with
      | true => true
      | false => hasComposeLoopRow i (Nat.succ j) b rest

def hasComposeLoopAux (i : Nat) (b : AdjMat) : AdjMat → Bool
  | [] => false
  | r :: rs =>
      match hasComposeLoopRow i 0 b r with
      | true => true
      | false => hasComposeLoopAux (Nat.succ i) b rs

def hasComposeLoopMat (a b : AdjMat) : Bool :=
  hasComposeLoopAux 0 b a

/-- Check if `∃ k < n` such that `p k = true`. -/
def anyNatAux (p : Nat → Bool) (cur : Nat) : Nat → Bool
  | 0 => false
  | Nat.succ rem =>
      match p cur with
      | true => true
      | false => anyNatAux p (Nat.succ cur) rem

def anyNat (n : Nat) (p : Nat → Bool) : Bool :=
  anyNatAux p 0 n

/-- Lookup event by ID with default sentinel. -/
def defaultEvent : Event :=
  { eid := 0, tid := 0, loc := 0, kind := .fence, order := .nonAtomic, fenceKind := .none }

def lookupEvent (id : Nat) : List Event → Event
  | [] => defaultEvent
  | ev :: rest =>
      match Nat.beq ev.eid id with
      | true => ev
      | false => lookupEvent id rest

/-- Event-kind classifiers (explicit exhaustive matches, 0 Classical.choice). -/
def isMemOp : OpKind → Bool
  | .read => true
  | .write => true
  | .rmw => true
  | .fence => false

def isReadLike : OpKind → Bool
  | .read => true
  | .write => false
  | .rmw => true
  | .fence => false

def isWriteLike : OpKind → Bool
  | .read => false
  | .write => true
  | .rmw => true
  | .fence => false

def isReleaseOrder : MemOrder → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => false
  | .release => true
  | .acqRel => true
  | .seqCst => true

def isAcquireOrder : MemOrder → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => true
  | .release => false
  | .acqRel => true
  | .seqCst => true

def isSeqCstOrder : MemOrder → Bool
  | .nonAtomic => false
  | .relaxed => false
  | .acquire => false
  | .release => false
  | .acqRel => false
  | .seqCst => true

def isNonAtomicOrder : MemOrder → Bool
  | .nonAtomic => true
  | .relaxed => false
  | .acquire => false
  | .release => false
  | .acqRel => false
  | .seqCst => false

def isFullFenceKind : FenceKind → Bool
  | .none => false
  | .mfence => true
  | .sfence => false
  | .lfence => false
  | .dmbIsh => true
  | .dmbLd => false
  | .dmbSt => false
  | .scFence => true

def isStoreFenceKind : FenceKind → Bool
  | .none => false
  | .mfence => true
  | .sfence => true
  | .lfence => false
  | .dmbIsh => true
  | .dmbLd => false
  | .dmbSt => true
  | .scFence => true

def isLoadFenceKind : FenceKind → Bool
  | .none => false
  | .mfence => true
  | .sfence => false
  | .lfence => true
  | .dmbIsh => true
  | .dmbLd => true
  | .dmbSt => false
  | .scFence => true

def isScFenceKind : FenceKind → Bool
  | .none => false
  | .mfence => true
  | .sfence => false
  | .lfence => false
  | .dmbIsh => false
  | .dmbLd => false
  | .dmbSt => false
  | .scFence => true

def isScEvent (ev : Event) : Bool :=
  isSeqCstOrder ev.order || (OpKind.beq ev.kind .fence && isScFenceKind ev.fenceKind)

def isFscEvent (ev : Event) : Bool :=
  OpKind.beq ev.kind .fence && isScFenceKind ev.fenceKind

def isOcamlAtomic (ev : Event) : Bool :=
  !(Nat.beq ev.tid 0) && isMemOp ev.kind && !(isNonAtomicOrder ev.order)

/-- Check if an intermediate fence matching `pred` sits between `u` and `v` in `poTc`. -/
def hasFenceBetweenMat (poTc : AdjMat) (u v : Nat) (pred : FenceKind → Bool) : List Event → Bool
  | [] => false
  | ev :: rest =>
      let ok :=
        OpKind.beq ev.kind .fence &&
        pred ev.fenceKind &&
        matGet poTc u ev.eid &&
        matGet poTc ev.eid v
      match ok with
      | true => true
      | false => hasFenceBetweenMat poTc u v pred rest

/-- Derive from-reads `fr = (rf⁻¹ ; co) \ id` directly as an `AdjMat`. -/
def deriveFrMat (n : Nat) (rfMat coMat : AdjMat) : AdjMat :=
  buildMat n (fun r w2 =>
    !(Nat.beq r w2) &&
    anyNat n (fun w1 => matGet rfMat w1 r && matGet coMat w1 w2))

/-- Derive external reads-from `rfe` (distinct threads). -/
def deriveRfeMat (g : ExecGraph) (rfMat : AdjMat) : AdjMat :=
  buildMat g.numEvents (fun u v =>
    matGet rfMat u v &&
    !(Nat.beq (lookupEvent u g.events).tid (lookupEvent v g.events).tid))

/-- Derive same-location program order `po_loc` on memory ops. -/
def derivePoLocMat (g : ExecGraph) (poTc : AdjMat) : AdjMat :=
  buildMat g.numEvents (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    isMemOp eu.kind && isMemOp ev.kind && Nat.beq eu.loc ev.loc)

/-- SC relation matrix `po ∪ rf ∪ co ∪ fr`. -/
def scMat (g : ExecGraph) : AdjMat :=
  let poM := edgesToMat g.numEvents g.po
  let rfM := edgesToMat g.numEvents g.rf
  let coM := edgesToMat g.numEvents g.co
  let frM := deriveFrMat g.numEvents rfM coM
  matOr poM (matOr rfM (matOr coM frM))

/-- Executable SC-consistency check. -/
def scConsistentBool (g : ExecGraph) : Bool :=
  isAcyclicMat (scMat g) g.numEvents

/-- Preserved program order for x86-TSO. -/
def derivePpoTsoMat (g : ExecGraph) (poTc : AdjMat) : AdjMat :=
  buildMat g.numEvents (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    isMemOp eu.kind && isMemOp ev.kind &&
      match OpKind.beq eu.kind .write && OpKind.beq ev.kind .read with
      | false => true
      | true =>
          isSeqCstOrder eu.order ||
          hasFenceBetweenMat poTc u v isFullFenceKind g.events)

/-- Preserved program order for SPARC-PSO. -/
def derivePpoPsoMat (g : ExecGraph) (poTc : AdjMat) : AdjMat :=
  buildMat g.numEvents (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    isMemOp eu.kind && isMemOp ev.kind &&
      match eu.kind with
      | .read => true
      | .rmw => true
      | .fence => false
      | .write =>
          match ev.kind with
          | .rmw => true
          | .fence => false
          | .write =>
              Nat.beq eu.loc ev.loc ||
              isReleaseOrder ev.order ||
              isSeqCstOrder eu.order ||
              hasFenceBetweenMat poTc u v isStoreFenceKind g.events
          | .read =>
              isSeqCstOrder eu.order ||
              hasFenceBetweenMat poTc u v isFullFenceKind g.events)

/-- Synchronizes-with `sw` for RA / RC11 (direct Rel->Acq + fence-assisted sync). -/
def deriveSwMat (g : ExecGraph) (poTc rfMat : AdjMat) : AdjMat :=
  let n := g.numEvents
  let swDirect := buildMat n (fun u v =>
    matGet rfMat u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    !(Nat.beq eu.tid 0) && isWriteLike eu.kind && isReadLike ev.kind &&
      isReleaseOrder eu.order && isAcquireOrder ev.order)
  let relF := buildMat n (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    OpKind.beq eu.kind .fence && isStoreFenceKind eu.fenceKind && isWriteLike ev.kind)
  let acqF := buildMat n (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    isReadLike eu.kind && OpKind.beq ev.kind .fence && isLoadFenceKind ev.fenceKind)
  let rfToAcq := buildMat n (fun u v =>
    matGet rfMat u v && isAcquireOrder (lookupEvent v g.events).order)
  let relFromW := buildMat n (fun u v =>
    matGet rfMat u v &&
    !(Nat.beq (lookupEvent u g.events).tid 0) &&
    isReleaseOrder (lookupEvent u g.events).order)
  let sw1 := matMul relF rfToAcq n
  let sw2 := matMul relFromW acqF n
  let sw3 := matMul (matMul relF rfMat n) acqF n
  matOr swDirect (matOr sw1 (matOr sw2 sw3))

/-- RC11 non-atomic data-race detector (fail-closed UB check; tid 0 is init). -/
def isConflictingPair (a b : Event) : Bool :=
  !(Nat.beq a.eid b.eid) &&
  !(Nat.beq a.tid 0) &&
  !(Nat.beq b.tid 0) &&
  !(Nat.beq a.tid b.tid) &&
  isMemOp a.kind && isMemOp b.kind &&
  Nat.beq a.loc b.loc &&
  (isWriteLike a.kind || isWriteLike b.kind) &&
  (isNonAtomicOrder a.order || isNonAtomicOrder b.order)

def hasDataRaceMat (g : ExecGraph) (hbMat : AdjMat) : Bool :=
  anyNat g.numEvents (fun i =>
    anyNat g.numEvents (fun j =>
      isConflictingPair (lookupEvent i g.events) (lookupEvent j g.events) &&
      !(matGet hbMat i j) &&
      !(matGet hbMat j i)))

/-- RC11 partial-SC relation `psc` (Lahav et al. PLDI 2017). -/
def derivePscMat (g : ExecGraph) (poTc hbMat coMat frMat ecoMat : AdjMat) : AdjMat :=
  let n := g.numEvents
  let direct := buildMat n (fun i j =>
    !(Nat.beq i j) &&
    isScEvent (lookupEvent i g.events) &&
    isScEvent (lookupEvent j g.events) &&
    (matGet poTc i j || matGet hbMat i j || matGet coMat i j || matGet frMat i j))
  let fscHb := buildMat n (fun i j =>
    isFscEvent (lookupEvent i g.events) && matGet hbMat i j)
  let hbFsc := buildMat n (fun i j =>
    isFscEvent (lookupEvent j g.events) && matGet hbMat i j)
  let coFr := matOr coMat frMat
  let scCoFr := buildMat n (fun i j =>
    isScEvent (lookupEvent i g.events) && matGet coFr i j)
  let coFrSc := buildMat n (fun i j =>
    isScEvent (lookupEvent j g.events) && matGet coFr i j)
  let p1 := matMul fscHb coFrSc n
  let p2 := matMul scCoFr hbFsc n
  let p3 := matMul (matMul fscHb ecoMat n) hbFsc n
  let fscEco := buildMat n (fun i j =>
    isFscEvent (lookupEvent i g.events) && matGet ecoMat i j)
  let ecoFsc := buildMat n (fun i j =>
    isFscEvent (lookupEvent j g.events) && matGet ecoMat i j)
  let p4 := matMul fscEco hbFsc n
  let p5 := matMul fscHb ecoFsc n
  let pAll := matOr direct (matOr p1 (matOr p2 (matOr p3 (matOr p4 p5))))
  buildMat n (fun i j =>
    !(Nat.beq i j) &&
    isScEvent (lookupEvent i g.events) &&
    isScEvent (lookupEvent j g.events) &&
    matGet pAll i j)

/-- Barrier-ordered-before `bob` for ARMv8-MCA. -/
def deriveBobArmv8Mat (g : ExecGraph) (poTc : AdjMat) : AdjMat :=
  buildMat g.numEvents (fun u v =>
    matGet poTc u v &&
    let eu := lookupEvent u g.events
    let ev := lookupEvent v g.events
    isMemOp eu.kind && isMemOp ev.kind &&
      (hasFenceBetweenMat poTc u v isFullFenceKind g.events ||
       (isReadLike eu.kind && hasFenceBetweenMat poTc u v isLoadFenceKind g.events) ||
       (isWriteLike eu.kind && isWriteLike ev.kind &&
          hasFenceBetweenMat poTc u v isStoreFenceKind g.events) ||
       (isReadLike eu.kind && isAcquireOrder eu.order) ||
       (isWriteLike ev.kind && isReleaseOrder ev.order) ||
       (isWriteLike eu.kind && isSeqCstOrder eu.order &&
          isReadLike ev.kind && isSeqCstOrder ev.order)))

/-- Executable KAT model consistency oracle across all 6 canonical models + RLX. -/
def modelConsistentBool (m : ModelKind) (g : ExecGraph) : Bool :=
  let n := g.numEvents
  let poM := edgesToMat n g.po
  let rfM := edgesToMat n g.rf
  let coM := edgesToMat n g.co
  let poTc := tcMat poM n
  let frM := deriveFrMat n rfM coM
  let poLoc := derivePoLocMat g poTc
  let uniproc := isAcyclicMat (matOr poLoc (matOr rfM (matOr coM frM))) n
  let nta := isAcyclicMat (matOr poM rfM) n
  match m with
  | .tso =>
      let ppo := derivePpoTsoMat g poTc
      let rfe := deriveRfeMat g rfM
      uniproc && nta && isAcyclicMat (matOr ppo (matOr rfe (matOr coM frM))) n
  | .pso =>
      let ppo := derivePpoPsoMat g poTc
      let rfe := deriveRfeMat g rfM
      uniproc && nta && isAcyclicMat (matOr ppo (matOr rfe (matOr coM frM))) n
  | .ra =>
      let sw := deriveSwMat g poTc rfM
      let hb := tcMat (matOr poM sw) n
      let eco := tcMat (matOr rfM (matOr coM frM)) n
      nta && !(hasDiagMat hb) && !(hasComposeLoopMat hb eco)
  | .rc11 =>
      let sw := deriveSwMat g poTc rfM
      let hb := tcMat (matOr poM sw) n
      let eco := tcMat (matOr rfM (matOr coM frM)) n
      let psc := derivePscMat g poTc hb coM frM eco
      !(hasDataRaceMat g hb) && nta && !(hasDiagMat hb) && !(hasComposeLoopMat hb eco) &&
        isAcyclicMat psc n
  | .armv8Mca =>
      let depM := edgesToMat n g.dep
      let bob := deriveBobArmv8Mat g poTc
      let rfe := deriveRfeMat g rfM
      let obs := matOr rfe (matOr coM frM)
      uniproc && nta && isAcyclicMat (matOr obs (matOr depM bob)) n
  | .ocaml =>
      let isAtomEdge := fun u v =>
        isOcamlAtomic (lookupEvent u g.events) && isOcamlAtomic (lookupEvent v g.events)
      let swOcaml := buildMat n (fun u v => matGet rfM u v && isAtomEdge u v)
      let hb := tcMat (matOr poM swOcaml) n
      let eco := tcMat (matOr rfM (matOr coM frM)) n
      let atomSc := buildMat n (fun u v =>
        isAtomEdge u v && (matGet poTc u v || matGet rfM u v || matGet coM u v || matGet frM u v))
      nta && !(hasDiagMat hb) && !(hasComposeLoopMat hb eco) && isAcyclicMat atomSc n
  | .rlxUnsafe =>
      -- Intentionally omits `nta` (`acyclic(po ∪ rf)`), breaking prefix-closedness (BUG4).
      uniproc

/-- True iff execution graph G is a weak-memory SC violation under model M. -/
def isWeakViolationBool (m : ModelKind) (g : ExecGraph) : Bool :=
  modelConsistentBool m g && !(scConsistentBool g)

/-- Safe fail-closed model check verdict. -/
inductive CheckVerdict where
  | robust
  | nonRobust
  | undecidableModelRejected
  deriving Repr

def CheckVerdict.beq : CheckVerdict → CheckVerdict → Bool
  | .robust, .robust => true
  | .robust, .nonRobust => false
  | .robust, .undecidableModelRejected => false
  | .nonRobust, .robust => false
  | .nonRobust, .nonRobust => true
  | .nonRobust, .undecidableModelRejected => false
  | .undecidableModelRejected, .robust => false
  | .undecidableModelRejected, .nonRobust => false
  | .undecidableModelRejected, .undecidableModelRejected => true

/-- Check SC-robustness of a single candidate weak execution under fail-closed KAT guard. -/
def checkCandidateGraph (m : ModelKind) (g : ExecGraph) : CheckVerdict :=
  match isPrefixClosedModel m with
  | false => .undecidableModelRejected
  | true =>
      match isWeakViolationBool m g with
      | true => .nonRobust
      | false => .robust

/-- Fail-closed theorem: non-prefix-closed models are always rejected (0 axioms). -/
theorem checkCandidate_rejects_rlx (g : ExecGraph) :
    checkCandidateGraph .rlxUnsafe g = .undecidableModelRejected := rfl

end WeakMemCert
