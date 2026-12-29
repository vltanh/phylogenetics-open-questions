module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic

@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace TourDefect

abbrev Table (X : Type*) := X → X → ℝ

/-- The cost of the successive edges of an open path. -/
def pathCost {X : Type*} (w : Table X) : List X → ℝ
  | [] | [_] => 0
  | x :: y :: xs => w x y + pathCost w (y :: xs)

/-- The tour starts at r and visits the non-root labels in traversal order. -/
def tour {X : Type*} (d : Table X) (r : X) : List X → ℝ
  | [] => 0
  | x :: xs => pathCost d ((r :: x :: xs) ++ [r])

/-- Algorithm 1 in backwards traversal order after its free choice of first edge. -/
def Yushmanov {X : Type*} (d : Table X) (r : X) : List X → Prop
  | [] | [_] => True
  | x :: y :: xs =>
    (∀ z ∈ y :: xs, d x y - d r y ≤ d x z - d r z) ∧ Yushmanov d r (y :: xs)

/-- Four-point slack with r held fixed. Every permutation of the other three
indices is tested. No inequality on repeated indices is required. -/
def RootDefectLE {X : Type*} (d : Table X) (r : X) (eps : ℝ) : Prop :=
  ∀ i j k, i ≠ r → j ≠ r → k ≠ r → i ≠ j → i ≠ k → j ≠ k →
    d i k + d r j ≤ max (d i j + d r k) (d j k + d r i) + eps

def centered {X : Type*} (d : Table X) (r i j : X) : ℝ :=
  d i j - d r i - d r j

/-- Every traversal produced on every subset is a minimum tour on that subset. -/
def HereditarilyOptimal {X : Type*} (d : Table X) : Prop :=
  ∀ r (p q : List X), r ∉ p → p.Nodup → p.Perm q → Yushmanov d r p →
    tour d r p ≤ tour d r q

/-- Uniform regret bound for all runs on a single rooted quartet restriction. -/
def QuartetBound {X : Type*} (d : Table X) (r : X) (eps : ℝ) : Prop :=
  ∀ p q : List X, p.length = 3 → r ∉ p → p.Nodup → p.Perm q →
    Yushmanov d r p → tour d r p ≤ tour d r q + eps

/-- Each group has a centre and two tips. The distinguished root belongs to its own group. -/
inductive Slot where | center | left | right
  deriving DecidableEq

abbrev Label := Option (ℕ × Slot)

def group (x : Label) : Option ℕ := x.map Prod.fst

def isCenter (x : Label) : Bool := match x with
  | some (_, .center) => true
  | _ => false

def blockDistance (x y : Label) : ℝ :=
  if x = y then 0 else if group x ≠ group y then 3
  else if isCenter x || isCenter y then 1 else 2

def block (i : ℕ) (bad : Bool) : List Label :=
  if bad then [some (i,.center), some (i,.left), some (i,.right)]
  else [some (i,.left), some (i,.center), some (i,.right)]

def blockOrder : ℕ → Bool → List Label
  | 0, _ => []
  | m+1, bad => block m bad ++ blockOrder m bad

end TourDefect
-- END SHARED DEFINITIONS

namespace TourDefectChallenge
open TourDefect
variable {X : Type*}

/-- Lemma 1. -/
theorem tour_identity (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (p : List X) :
    tour d r p = pathCost (centered d r) p + 2 * (p.map (d r)).sum := by
  sorry

/-- Theorem 2. -/
theorem tour_bound (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X) (eps : ℝ)
    (he : 0 ≤ eps) (hl : RootDefectLE d r eps) (p q : List X) (un : p.Nodup)
    (nr : r ∉ p) (perm : p.Perm q) (greedy : Yushmanov d r p) :
    tour d r p ≤ tour d r q + (p.length - 2 : ℕ) * eps := by
  sorry

/-- Lemma 3. -/
theorem quartet_witness (d : Table X) (hd : ∀ i j, d i j = d j i) (r x y z : X) :
    ∃ p q : List X, p.Perm [x,y,z] ∧ p.Perm q ∧ Yushmanov d r p ∧
      tour d r p - tour d r q = d r x + d y z -
        max (d r y + d x z) (d r z + d x y) := by
  sorry

/-- Theorem 4. -/
theorem quartet_calibration (d : Table X) (hd : ∀ i j, d i j = d j i) (r : X)
    (eps : ℝ) (he : 0 ≤ eps) : RootDefectLE d r eps ↔ QuartetBound d r eps := by
  sorry

/-- Corollary 5. -/
theorem hereditary_iff_four_point (d : Table X) (hd : ∀ i j, d i j = d j i) :
    HereditarilyOptimal d ↔ ∀ r, RootDefectLE d r 0 := by
  sorry

/-- Proposition 6(a). -/
theorem block_metric (x y z : Label) :
    0 ≤ blockDistance x y ∧ (blockDistance x y = 0 ↔ x = y) ∧
    blockDistance x y = blockDistance y x ∧
    blockDistance x z ≤ blockDistance x y + blockDistance y z ∧
    RootDefectLE blockDistance x 1 := by
  sorry

/-- Proposition 6(b). -/
theorem linear_gap (m : ℕ) :
    (blockOrder m true).length = 3*m ∧ (blockOrder m true).Nodup ∧
    none ∉ blockOrder m true ∧ (blockOrder m true).Perm (blockOrder m false) ∧
    Yushmanov blockDistance none (blockOrder m true) ∧
    tour blockDistance none (blockOrder m true) - tour blockDistance none (blockOrder m false) = m := by
  sorry

/-- Proposition 6(c). -/
theorem block_slack_iff (eps : ℝ) : (∀ r, RootDefectLE blockDistance r eps) ↔ 1 ≤ eps := by
  sorry

end TourDefectChallenge
