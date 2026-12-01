module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace AffineHistory

abbrev Mask (k : Nat) := Finset (Fin k)
abbrev Ages (k : Nat) := Fin k → Nat

/-- Columns in a prefix are stored newest first. Never-active rows receive the prefix length. -/
def ages {k} (h : List (Mask k)) (i : Fin k) : Nat :=
  h.findIdx (fun s => decide (i ∈ s))

/-- The most recent non-double-gap projection was an advance of i alone. -/
def active {k} (i j : Fin k) : List (Mask k) → Bool
  | [] => false
  | s :: h => if j ∈ s then false else if i ∈ s then true else active i j h

def move {k} (a : Ages k) (s : Mask k) : Ages k :=
  fun i => if i ∈ s then 0 else a i + 1

def sameShape {k} (a b : Ages k) : Prop :=
  ∀ i j, a i < a j ↔ b i < b j

/-- Count each one-sided pair once, with its moving row first. -/
def openings {k} (a : Ages k) (s : Mask k) : Nat :=
  ∑ i ∈ s, (Finset.univ.filter (fun j => j ∉ s ∧ a j ≤ a i)).card

/-- Count starts of projected runs directly, skipping all double gaps. -/
def projectedOpenings {k} (h : List (Mask k)) (s : Mask k) : Nat :=
  ∑ i ∈ s, (Finset.univ.filter (fun j => j ∉ s ∧ active i j h = false)).card

/-- Future columns are supplied chronologically. -/
def future {k} (a : Ages k) : List (Mask k) → Nat
  | [] => 0
  | s :: rest => openings a s + future (move a s) rest

/-- Independently scan each projected pair in the actual prefix at every new column. -/
def projectedFuture {k} (h : List (Mask k)) : List (Mask k) → Nat
  | [] => 0
  | s :: rest => projectedOpenings h s + projectedFuture (s :: h) rest

/-- A surjection onto a finite interval presents an ordered partition, newest block first. -/
def blockHistory {k m} (rank : Fin k → Fin m) : List (Mask k) :=
  List.ofFn (fun t : Fin m => Finset.univ.filter (fun i => rank i = t))

/-- A legal completion from the all-ones coordinate on strings of length two when k ≥ 2. -/
def probeFinish {k} (i : Fin k) : List (Mask k) := [{i}, Finset.univ.erase i]

/-- A legal prefix ending at the all-ones coordinate. -/
def midpoint {k} (h : List (Mask k)) : Prop :=
  (∀ s ∈ h, s.Nonempty) ∧
  (∀ i, (h.filter (fun s => decide (i ∈ s))).length = 1)

/-- Ordered partitions represented by their strict block order, including ties. -/
def Shapes (k : Nat) := {r : Fin k → Fin k → Prop //
  ∃ (m : Nat) (rank : Fin k → Fin m), Function.Surjective rank ∧
    ∀ i j, r i j ↔ rank i < rank j}

end AffineHistory

namespace AffineHistoryChallenge
open AffineHistory

theorem future_exact {k} (h f : List (Mask k)) :
    future (ages h) f = projectedFuture h f := by
  sorry

theorem shape_characterization {k} (a b : Ages k) :
    (sameShape a b ↔ ∀ f, future a f = future b f) ∧
    (sameShape a b ↔ ∀ i, openings a {i} = openings b {i}) := by
  sorry

theorem realizes_shape {k m} (rank : Fin k → Fin m) (onto : Function.Surjective rank) :
    (∀ s ∈ blockHistory rank, s.Nonempty) ∧
    (∀ i, ((blockHistory rank).filter (fun s => decide (i ∈ s))).length = 1) ∧
    (∀ i, ages (blockHistory rank) i = (rank i).val) := by
  sorry

theorem completed_probe {k} (a : Ages k) (i : Fin k) :
    future a (probeFinish i) = openings a {i} + (k - 1) := by
  sorry

theorem completed_shape {k} (a b : Ages k) :
    sameShape a b ↔ ∀ i, future a (probeFinish i) = future b (probeFinish i) := by
  sorry

theorem probe_legal {k} (hk : 2 ≤ k) (i : Fin k) :
    (∀ s ∈ probeFinish i, s.Nonempty) ∧
    (∀ j, ((probeFinish i).filter (fun s => decide (j ∈ s))).length = 1) := by
  sorry

theorem affine_cost_shape {k} (a b : Ages k) (base : List (Mask k) → Nat)
    {g : Nat} (hg : 0 < g) : sameShape a b ↔
      ∀ i, base (probeFinish i) + g * future a (probeFinish i) =
        base (probeFinish i) + g * future b (probeFinish i) := by
  sorry

theorem memory_lower_bound {k} (hk : 2 ≤ k) {M : Type*} (encode : List (Mask k) → M)
    (predict : M → Fin k → Nat) (base : List (Mask k) → Nat) {g : Nat} (hg : 0 < g)
    (correct : ∀ h, midpoint h → ∀ i, (∀ s ∈ probeFinish i, s.Nonempty) →
      predict (encode h) i = base (probeFinish i) + g * future (ages h) (probeFinish i)) :
    Nonempty (Shapes k ↪ M) := by
  sorry

theorem memory_upper_bound (k : Nat) :
    ∃ (encode : List (Mask k) → Shapes k) (predict : Shapes k → List (Mask k) → Nat),
      ∀ h f, predict (encode h) f = projectedFuture h f := by
  sorry

end AffineHistoryChallenge
