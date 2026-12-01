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
