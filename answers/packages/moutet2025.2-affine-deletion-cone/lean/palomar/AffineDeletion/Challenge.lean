import Mathlib

/-! Exact deletion-event semantics and finite alignment model. -/
namespace AffineDeletion

inductive Symbol where
  | absent | kept | lost
  deriving DecidableEq, Repr

def nextFlag (b : Bool) : Symbol → Bool
  | .absent => b
  | .kept => false
  | .lost => true

def opening (b : Bool) : Symbol → ℕ
  | .lost => if b then 0 else 1
  | _ => 0

def runs : Bool → List Symbol → ℕ
  | _, [] => 0
  | b, a :: s => opening b a + runs (nextFlag b a) s

/-- The middle case is a surviving character, the last a newly deleted character.
    The impossible insertion pair is excluded by `Feasible`. -/
def encode (parent child : Bool) : Symbol :=
  if child then .kept else if parent then .lost else .absent

def Allowed : Symbol → Symbol → Prop
  | .absent, .absent => True
  | .kept, _ => True
  | .lost, .absent => True
  | .lost, .lost => True
  | _, _ => False

def childErasure (old new : Symbol) : ℕ :=
  if old = .kept ∧ new ≠ .kept then 1 else 0

def pending (newFlag oldFlag : Bool) : ℕ :=
  if oldFlag = true ∧ newFlag = false then 1 else 0

abbrev Row (m : ℕ) := Fin m → Bool

def Included {m : ℕ} (C A : Row m) : Prop :=
  ∀ i, C i = true → A i = true

def edgeWord {m : ℕ} (P C : Row m) : List Symbol :=
  List.ofFn (fun i => encode (P i) (C i))

def events {m : ℕ} (P C : Row m) : ℕ := runs false (edgeWord P C)

def erasedN {m : ℕ} (C A : Row m) : ℕ :=
  ∑ i, if A i = true ∧ C i = false then 1 else 0

def erased {m : ℕ} (C A : Row m) : ℝ := erasedN C A

def size {m : ℕ} (A : Row m) : ℝ := ∑ i, if A i then 1 else 0

def lostLength {m : ℕ} (P C : Row m) : ℕ :=
  ∑ i, if P i = true ∧ C i = false then 1 else 0

def edgeCost {m : ℕ} (α β : ℝ) (P C : Row m) : ℝ :=
  α * events P C + β * (size P - size C)

variable {V E : Type*} [Fintype V] [Fintype E]

def Feasible {m : ℕ} (src dst : E → V) (A : V → Row m) : Prop :=
  ∀ e, Included (A (dst e)) (A (src e))

def NoOut (src : E → V) (v : V) : Prop := ∀ e, src e ≠ v

inductive Reach (src dst : E → V) : V → V → Prop
  | refl (v) : Reach src dst v v
  | step (e) {w} : Reach src dst (dst e) w → Reach src dst (src e) w

noncomputable def canonical {m : ℕ} (src dst : E → V)
    (obs : V → Row m) (v : V) (i : Fin m) : Bool := by
  classical
  exact decide (∃ l, NoOut src l ∧ Reach src dst v l ∧ obs l i = true)

def FitsLeaves {m : ℕ} (src : E → V) (obs A : V → Row m) : Prop :=
  ∀ v, NoOut src v → A v = obs v

def totalCost {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A : V → Row m) : ℝ := ∑ e, edgeCost (α e) (β e) (A (src e)) (A (dst e))

def eventSlack {m : ℕ} (P C P' C' : Row m) : ℝ :=
  (events P C : ℝ) + erased C' C - events P' C'

noncomputable def coefficient (src dst : E → V) (α β : E → ℝ) (v : V) : ℝ := by
  classical
  exact (∑ e, if src e = v then β e else 0) -
    ∑ e, if dst e = v then β e + α e else 0

noncomputable def degree (f : E → V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => f e = v)).card

def fullRow : Row 3 := ![true, true, true]
def earlyRow : Row 3 := ![true, false, true]
def leftRow : Row 3 := ![true, false, false]
def rightRow : Row 3 := ![false, false, true]
def tipRow (b : Bool) : Row 3 := if b then leftRow else rightRow

def forkCost {K : Type*} [Fintype K] (a b : ℝ) (α β : K → ℝ)
    (side : K → Bool) (middle : Row 3) : ℝ :=
  edgeCost a b fullRow middle + ∑ k, edgeCost (α k) (β k) middle (tipRow (side k))

abbrev ForkNode (K L : Type*) := (Bool ⊕ K) ⊕ L
abbrev ForkArc (K L : Type*) := (Unit ⊕ K) ⊕ L

def forkRoot {K L : Type*} : ForkNode K L := Sum.inl (Sum.inl false)
def forkMiddle {K L : Type*} : ForkNode K L := Sum.inl (Sum.inl true)
def forkTip {K L : Type*} (k : K) : ForkNode K L := Sum.inl (Sum.inr k)
def forkOutside {K L : Type*} (l : L) : ForkNode K L := Sum.inr l

def forkSrc {K L : Type*} : ForkArc K L → ForkNode K L
  | .inl (.inl _) => forkRoot
  | .inl (.inr _) => forkMiddle
  | .inr _ => forkRoot

def forkDst {K L : Type*} : ForkArc K L → ForkNode K L
  | .inl (.inl _) => forkMiddle
  | .inl (.inr k) => forkTip k
  | .inr l => forkOutside l

def forkRows {K L : Type*} (side : K → Bool) (middle : Row 3) : ForkNode K L → Row 3
  | .inl (.inl false) => fullRow
  | .inl (.inl true) => middle
  | .inl (.inr k) => tipRow (side k)
  | .inr _ => fullRow

def forkWeight {K L : Type*} (a : ℝ) (α : K → ℝ) (γ : L → ℝ) : ForkArc K L → ℝ
  | .inl (.inl _) => a
  | .inl (.inr k) => α k
  | .inr l => γ l

def thresholdSide (d : ℕ) (i : Fin d) : Bool := decide (i.val = 0)

def thresholdRows (d : ℕ) (middle : Row 3) : ForkNode (Fin d) (Fin (d - 1)) → Row 3 :=
  forkRows (thresholdSide d) middle

end AffineDeletion

namespace AffineDeletionChallenge
open AffineDeletion
variable {V E : Type*} [Fintype V] [Fintype E]
variable {K L : Type*} [Fintype K] [Fintype L]

theorem events_nested {m : ℕ} (P C P' C' : Row m)
    (hp : Included P' P) (hc : Included C' C) :
    events P' C' ≤ events P C + erasedN C' C := by
  sorry

theorem length_is_deleted_residues {m : ℕ} (P C : Row m) (h : Included C P) :
    size P - size C = (lostLength P C : ℝ) := by
  sorry

theorem cost_decomposition {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v)) :
    totalCost src dst α β A - totalCost src dst α β C =
      (∑ v, coefficient src dst α β v * erased (C v) (A v)) +
      ∑ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) := by
  sorry

theorem cost_gap {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (ha : ∀ e, 0 ≤ α e) (hsub : ∀ v, Included (C v) (A v)) :
    (∑ v, coefficient src dst α β v * erased (C v) (A v)) ≤
      totalCost src dst α β A - totalCost src dst α β C := by
  sorry

theorem exact_optimizer_criterion {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (A C : V → Row m) (hsub : ∀ v, Included (C v) (A v))
    (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, 0 ≤ coefficient src dst α β v * erased (C v) (A v)) :
    totalCost src dst α β A = totalCost src dst α β C ↔
      (∀ v, coefficient src dst α β v * erased (C v) (A v) = 0) ∧
      (∀ e, α e * eventSlack (A (src e)) (A (dst e)) (C (src e)) (C (dst e)) = 0) := by
  sorry

theorem canonical_feasible {m : ℕ} (src dst : E → V) (obs : V → Row m) :
    Feasible src dst (canonical src dst obs) := by
  sorry

theorem canonical_at_leaf {m : ℕ} (src dst : E → V) (obs : V → Row m)
    (v : V) (hv : NoOut src v) : canonical src dst obs v = obs v := by
  sorry

theorem canonical_below {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    ∀ v, Included (canonical src dst obs v) (A v) := by
  sorry

theorem canonical_optimal {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 ≤ coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst α β (canonical src dst obs) ≤ totalCost src dst α β A := by
  sorry

theorem canonical_unique {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, ¬ NoOut src v → 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  sorry

theorem canonical_root_fixed {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) (r : V)
    (hcover : ∀ i, ∃ l, NoOut src l ∧ Reach src dst r l ∧ obs l i = true) :
    canonical src dst obs r = A r := by
  sorry

theorem canonical_unique_with_fixed {m : ℕ} (src dst : E → V) (α β : E → ℝ)
    (obs A : V → Row m) (ha : ∀ e, 0 ≤ α e)
    (hc : ∀ v, canonical src dst obs v = A v ∨ 0 < coefficient src dst α β v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst α β A = totalCost src dst α β (canonical src dst obs)) :
    A = canonical src dst obs := by
  sorry

theorem uniform_coefficient_bound (src dst : E → V) (α β : ℝ) (v : V)
    (d : ℕ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hin : degree dst v ≤ 1) (hout : d ≤ degree src v) :
    ((d : ℝ) - 1) * β - α ≤ coefficient src dst (fun _ => α) (fun _ => β) v := by
  sorry

theorem common_cost_optimal {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α ≤ ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A) :
    totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs) ≤
      totalCost src dst (fun _ => α) (fun _ => β) A := by
  sorry

theorem common_cost_unique {m : ℕ} (src dst : E → V) (obs A : V → Row m)
    (d : ℕ) (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hthreshold : α < ((d : ℝ) - 1) * β)
    (hdegree : ∀ v, ¬ NoOut src v → degree dst v ≤ 1 ∧ d ≤ degree src v)
    (hA : Feasible src dst A) (hfit : FitsLeaves src obs A)
    (heq : totalCost src dst (fun _ => α) (fun _ => β) A =
      totalCost src dst (fun _ => α) (fun _ => β) (canonical src dst obs)) :
    A = canonical src dst obs := by
  sorry

theorem fork_cost_identity {K : Type*} [Fintype K] (a b : ℝ) (α β : K → ℝ)
    (side : K → Bool) :
    forkCost a b α β side earlyRow - forkCost a b α β side fullRow =
      a - ((∑ k, β k) - b) := by
  sorry

theorem fork_canonical [Nonempty K] [Nonempty L] (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    canonical (@forkSrc K L) forkDst (forkRows side earlyRow) = forkRows side earlyRow := by
  sorry

theorem realized_fork_gap [Nonempty K] [Nonempty L] (a b : ℝ) (α β : K → ℝ)
    (γ δ : L → ℝ) (side : K → Bool) (ht : ∃ k, side k = true) (hf : ∃ k, side k = false) :
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) -
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) = a - ((∑ k, β k) - b) := by
  sorry

theorem realized_fork_counterexample [Nonempty K] [Nonempty L] (a b : ℝ)
    (α β : K → ℝ) (γ δ : L → ℝ) (side : K → Bool)
    (ht : ∃ k, side k = true) (hf : ∃ k, side k = false)
    (hfail : (∑ k, β k) - b < a) :
    Feasible (@forkSrc K L) forkDst (forkRows side fullRow) ∧
    FitsLeaves (@forkSrc K L) (forkRows side earlyRow) (forkRows side fullRow) ∧
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (forkRows side fullRow) <
    totalCost (@forkSrc K L) forkDst (forkWeight a α γ) (forkWeight b β δ)
      (canonical forkSrc forkDst (forkRows side earlyRow)) := by
  sorry

theorem threshold_degree (d : ℕ) (hd : 2 ≤ d) :
    ∀ v : ForkNode (Fin d) (Fin (d - 1)), ¬ NoOut forkSrc v →
      degree forkDst v ≤ 1 ∧ d ≤ degree forkSrc v := by
  sorry

theorem common_threshold_failure (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (hfail : ((d : ℝ) - 1) * β < α) :
    Feasible (@forkSrc (Fin d) (Fin (d - 1))) forkDst (thresholdRows d fullRow) ∧
    FitsLeaves forkSrc (thresholdRows d earlyRow) (thresholdRows d fullRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) <
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  sorry

theorem common_threshold_tie (d : ℕ) (hd : 2 ≤ d) (α β : ℝ)
    (heq : ((d : ℝ) - 1) * β = α) :
    thresholdRows d fullRow ≠ canonical (@forkSrc (Fin d) (Fin (d - 1))) forkDst
      (thresholdRows d earlyRow) ∧
    totalCost forkSrc forkDst (fun _ => α) (fun _ => β) (thresholdRows d fullRow) =
      totalCost forkSrc forkDst (fun _ => α) (fun _ => β)
        (canonical forkSrc forkDst (thresholdRows d earlyRow)) := by
  sorry

end AffineDeletionChallenge
