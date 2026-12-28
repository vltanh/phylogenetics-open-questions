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

/-- Direction of the last pair column after double gaps have been erased. -/
inductive Dir where
  | left | right | neutral
  deriving DecidableEq

structure Costs (α : Type*) where
  gapOpen : Nat
  extend : Nat
  subst : α → α → Nat

def direction {k} (a : Ages k) (i j : Fin k) : Dir :=
  if a i < a j then .left else if a j < a i then .right else .neutral

def readDirection {k} (h : List (Mask k)) (i j : Fin k) : Dir :=
  if active i j h then .left else if active j i h then .right else .neutral

def gap {α} (c : Costs α) (q d : Dir) : Nat :=
  c.extend + if q = d then 0 else c.gapOpen

def costStep {α} (c : Costs α) (q : Dir) : Option α → Option α → Nat
  | some x, some y => c.subst x y
  | some _, none => gap c q .left
  | none, some _ => gap c q .right
  | none, none => 0

def dirStep {α : Type*} (q : Dir) : Option α → Option α → Dir
  | some _, some _ => .neutral
  | some _, none => .left
  | none, some _ => .right
  | none, none => q

/-- Pairwise DP with the direction from the already aligned prefix. -/
def best {α} (c : Costs α) (q : Dir) : List α → List α → Nat
  | [], [] => 0
  | _ :: xs, [] => gap c q .left + best c .left xs []
  | [], _ :: ys => gap c q .right + best c .right [] ys
  | x :: xs, y :: ys =>
    min (gap c q .left + best c .left xs (y :: ys))
      (min (gap c q .right + best c .right (x :: xs) ys)
        (c.subst x y + best c .neutral xs ys))
termination_by xs ys => xs.length + ys.length

def attach {α : Type*} (x : Option α) (xs : List α) : List α :=
  match x with
  | some a => a :: xs
  | none => xs

abbrev Column (k : Nat) (α : Type*) := Fin k → Option α

def support {k α} (col : Column k α) : Mask k :=
  Finset.univ.filter (fun i => (col i).isSome)

def pairSum {k} (f : Fin k → Fin k → Nat) : Nat :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (i < ·), f i j

def heuristic {k α} (c : Costs α) (a : Ages k) (xs : Fin k → List α) : Nat :=
  pairSum fun i j => best c (direction a i j) (xs i) (xs j)

def edge {k α} (c : Costs α) (a : Ages k) (col : Column k α) : Nat :=
  pairSum fun i j => costStep c (direction a i j) (col i) (col j)

/-- The actual suffix words emitted by the supplied columns. -/
def words {k α} (f : List (Column k α)) (i : Fin k) : List α :=
  f.filterMap (fun col => col i)

/-- Direct, directional projected-pair cost. A double gap neither costs nor resets a run. -/
def pairCost {α} (c : Costs α) (q : Dir) : List (Option α × Option α) → Nat
  | [] => 0
  | (x,y) :: tail => costStep c q x y + pairCost c (dirStep q x y) tail

/-- Every column consumes an input character in at least one of the two rows. -/
def isPairAlignment {α : Type*} (xs ys : List α) (p : List (Option α × Option α)) : Prop :=
  p.filterMap Prod.fst = xs ∧ p.filterMap Prod.snd = ys ∧
    ∀ v ∈ p, v.1.isSome ∨ v.2.isSome

def projectedCost {k α} (c : Costs α) (h : List (Mask k)) (f : List (Column k α)) : Nat :=
  pairSum fun i j => pairCost c (readDirection h i j) (f.map fun col => (col i, col j))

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

theorem pair_optimum {α} (c : Costs α) (q : Dir) (xs ys : List α) :
    IsLeast {n | ∃ p, isPairAlignment xs ys p ∧ pairCost c q p = n} (best c q xs ys) := by
  sorry

theorem heuristic_consistent {k α} (c : Costs α) (a : Ages k)
    (col : Column k α) (xs : Fin k → List α) :
    heuristic c a (fun _ => []) = 0 ∧
    heuristic c a (fun i => attach (col i) (xs i)) ≤
      edge c a col + heuristic c (move a (support col)) xs := by
  sorry

theorem heuristic_admissible {k α} (c : Costs α) (h : List (Mask k)) (f : List (Column k α)) :
    heuristic c (ages h) (words f) ≤ projectedCost c h f := by
  sorry

end AffineHistoryChallenge
