module
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace GapJoin

/-- A row's boundary ages on the two sides of a join and its multiplicity. -/
structure Row where
  left : Nat
  right : Nat
  wt : Nat
  deriving DecidableEq, Repr

def mass (xs : List Row) : Nat := (xs.map Row.wt).sum

def pairs {α β} (f : α → β → Nat) (xs : List α) (ys : List β) : Nat :=
  (xs.map fun a => (ys.map (f a)).sum).sum

def rightCost (a b : Row) : Nat := if a.right < b.right then a.wt * b.wt else 0

def domCost (a b : Row) : Nat := if a.left < b.left then rightCost a b else 0

def Sorted (xs : List Row) : Prop := xs.Pairwise (fun a b => a.right ≤ b.right)

/-- The second result counts inspected list heads, charging a tail scan when sources run out. -/
def sweep : List Row → List Row → Nat → Nat × Nat
  | [], ys, seen => (seen * mass ys, ys.length)
  | _ :: _, [], _ => (0, 0)
  | a :: xs, b :: ys, seen =>
    if a.right < b.right then
      let recResult := sweep xs (b :: ys) (seen + a.wt)
      (recResult.1, recResult.2 + 1)
    else
      let recResult := sweep (a :: xs) ys seen
      (seen * b.wt + recResult.1, recResult.2 + 1)
termination_by xs ys _ => xs.length + ys.length

/-- Ranks live in [lo, lo + 2^depth). Both lists arrive sorted by right age.
The second result charges one call, one inspection per partitioned row, and the sweep inspections. -/
def solve : Nat → Nat → List Row → List Row → Nat × Nat
  | 0, _, _, _ => (0, 1)
  | depth + 1, lo, xs, ys =>
    let mid := lo + 2^depth
    let (xlo, xhi) := xs.partition (fun a => a.left < mid)
    let (ylo, yhi) := ys.partition (fun a => a.left < mid)
    let l := solve depth lo xlo ylo
    let r := solve depth mid xhi yhi
    let s := sweep xlo yhi 0
    (l.1 + r.1 + s.1, l.2 + r.2 + s.2 + xs.length + ys.length + 1)

def bounded (lo hi : Nat) (xs : List Row) : Prop :=
  ∀ x ∈ xs, lo ≤ x.left ∧ x.left < hi

def ordered (xs : List Row) : List Row :=
  xs.mergeSort (fun a b => decide (a.right ≤ b.right))

/-- Sum the two directed dominance counts after arranging each group by its right ranks. -/
def join (depth : Nat) (xs ys : List Row) : Nat × Nat :=
  let a := ordered xs
  let b := ordered ys
  let ab := solve depth 0 a b
  let ba := solve depth 0 b a
  (ab.1 + ba.1, ab.2 + ba.2)

abbrev Col (I : Type*) := I → Bool

/-- The nearest occupied column, with length as the sentinel for a row of gaps. -/
def age {I} (h : List (Col I)) (i : I) := h.findIdx (fun c => c i)

/-- A projected column after erasing double gaps. -/
def symbol : Bool → Bool → Option Ordering
  | true, true => some .eq
  | true, false => some .lt
  | false, true => some .gt
  | false, false => none

def projection {I} (h : List (Col I)) (i j : I) : List Ordering :=
  h.filterMap (fun c => symbol (c i) (c j))

def runCount (last : Ordering) : List Ordering → Nat
  | [] => 0
  | x :: xs => (if x ≠ .eq ∧ x ≠ last then 1 else 0) + runCount x xs

def sameGap (u v : Ordering) : Nat := if u ≠ .eq ∧ u = v then 1 else 0

def rankDir (u v : Nat) : Ordering :=
  if u < v then .lt else if v < u then .gt else .eq

def profile {I} (leftRank : Nat → Nat) (p s : List (Col I)) (wt : I → Nat) (i : I) : Row :=
  ⟨leftRank (age p.reverse i), age s i, wt i⟩

def gapTotal {I} (xs ys : List I) (wt : I → Nat) (h : List (Col I)) : Nat :=
  pairs (fun i j => wt i * wt j * runCount .eq (projection h i j)) xs ys

/-- Both inputs are already in increasing right-coordinate order. -/
def joinSorted (d : Nat) (a b : List Row) : Nat × Nat :=
  let ab := solve d 0 a b
  let ba := solve d 0 b a
  (ab.1 + ba.1, ab.2 + ba.2)

def swap (a : Row) : Row := ⟨a.right,a.left,a.wt⟩

def columnRow {I} (p : List (Col I)) (c : Col I) (w : I → Nat) (i : I) : Row :=
  swap (profile id p [c] w i)

def columnMass {I} (q : Bool) (c : Col I) (w : I → Nat) (xs : List I) : Nat :=
  (xs.map fun i => if c i = q then w i else 0).sum

def singleTotal {I} (c : Col I) (w : I → Nat) (xs ys : List I) : Nat :=
  columnMass true c w xs * columnMass false c w ys +
  columnMass false c w xs * columnMass true c w ys

end GapJoin

namespace GapJoinChallenge
open GapJoin

theorem first_direction {I} (cs : List (Col I)) (i j : I) :
    (projection cs i j).headD .eq = rankDir (age cs i) (age cs j) := by
  sorry

theorem pair_join {I} (p s : List (Col I)) (wt : I → Nat) (i j : I) :
    wt i * wt j * runCount .eq (projection (p++s) i j) +
      (domCost (profile id p s wt i) (profile id p s wt j)
        + domCost (profile id p s wt j) (profile id p s wt i)) =
      wt i * wt j * runCount .eq (projection p i j) + wt i * wt j * runCount .eq (projection s i j) := by
  sorry

theorem sweep_spec (xs ys : List Row) (seen : Nat) (sx : Sorted xs) (sy : Sorted ys) :
    (sweep xs ys seen).1 = seen * mass ys + pairs rightCost xs ys ∧
    (sweep xs ys seen).2 ≤ xs.length + ys.length := by
  sorry

theorem solve_spec (depth lo : Nat) (xs ys : List Row)
    (bx : bounded lo (lo+2^depth) xs) (by' : bounded lo (lo+2^depth) ys)
    (sx : Sorted xs) (sy : Sorted ys) :
    (solve depth lo xs ys).1 = pairs domCost xs ys ∧
    (solve depth lo xs ys).2 + 1 ≤ 2*depth*(xs.length+ys.length) + 2^(depth+1) := by
  sorry

theorem join_spec (depth : Nat) (xs ys : List Row) (hx : bounded 0 (2^depth) xs)
    (hy : bounded 0 (2^depth) ys) :
    (join depth xs ys).1 = pairs (fun a b => domCost a b + domCost b a) xs ys ∧
    (join depth xs ys).2 + 2 ≤ 4*depth*(xs.length+ys.length) + 2^(depth+2) := by
  sorry

theorem compress {I} (ids : List I) (f : I → Nat) :
    ∃ rank : Nat → Nat, (∀ i ∈ ids, rank (f i) < ids.length) ∧
      ∀ i ∈ ids, ∀ j ∈ ids, rank (f i) < rank (f j) ↔ f i < f j := by
  sorry

theorem gap_join {I} (p s : List (Col I)) (xs ys : List I) (rank : Nat → Nat)
    (weights : I → Nat) (depth : Nat)
    (hr : ∀ i ∈ xs++ys, ∀ j ∈ xs++ys, rank (age p.reverse i) < rank (age p.reverse j) ↔
      age p.reverse i < age p.reverse j)
    (hb : ∀ i ∈ xs++ys, rank (age p.reverse i) < 2^depth) :
    gapTotal xs ys weights (p++s) +
      (join depth (xs.map (profile rank p s weights)) (ys.map (profile rank p s weights))).1 =
    gapTotal xs ys weights p + gapTotal xs ys weights s := by
  sorry

theorem rank_work (xs ys : List Row) (n : Nat) (hn : n = xs.length + ys.length)
    (hx : bounded 0 n xs) (hy : bounded 0 n ys) :
    (join (Nat.log 2 n + 1) xs ys).2 + 2 ≤
      4*(Nat.log 2 n + 1)*n + 8*(max 1 n) := by
  sorry

theorem column_total {I} (c : Col I) (w : I → Nat) (xs ys : List I) :
    gapTotal xs ys w [c] = singleTotal c w xs ys := by
  sorry

theorem column_update {I} (p : List (Col I)) (c : Col I) (w : I → Nat) (xs ys : List I)
    (sx : Sorted (xs.map (columnRow p c w))) (sy : Sorted (ys.map (columnRow p c w))) :
    gapTotal xs ys w (p++[c]) +
        (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).1 =
      gapTotal xs ys w p + singleTotal c w xs ys ∧
    (joinSorted 1 (xs.map (columnRow p c w)) (ys.map (columnRow p c w))).2 + 2 ≤
      4 * (xs.length + ys.length) + 8 := by
  sorry

end GapJoinChallenge
