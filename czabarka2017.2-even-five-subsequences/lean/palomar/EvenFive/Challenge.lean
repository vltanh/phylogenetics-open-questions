import Mathlib

/-! Independent primitive definitions; only ten intentional target holes. -/
namespace EvenFive

inductive RTree where
  | leaf : RTree
  | node (left right : RTree) : RTree
  deriving DecidableEq, Repr

open RTree

@[simp] def leaves : RTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

def c2 (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) / 2
def c3 (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6
def cross (a b : ℕ) : ℚ := c2 a * c3 b + c3 a * c2 b
def q5 : RTree → ℚ
  | .leaf => 0
  | .node l r => q5 l + q5 r + cross (leaves l) (leaves r)

def P (n : ℕ) : ℚ :=
  (n : ℚ) * ((n : ℚ)-1) * ((n : ℚ)-2) * ((n : ℚ)-4) *
    (7*(n : ℚ)-11) / 1260
def G (a b : ℕ) : ℚ :=
  (a : ℚ) * (b : ℚ) * ((a : ℚ)-(b : ℚ))^2 *
    (7*((a : ℚ)+(b : ℚ))-27) / 252
def energy (t : RTree) : ℚ := P (leaves t) - q5 t

def penalties : RTree → ℚ
  | .leaf => 0
  | .node l r => penalties l + penalties r + G (leaves l) (leaves r)

def threeBase : RTree := .node .leaf (.node .leaf .leaf)
def fourBase : RTree := .node (.node .leaf .leaf) (.node .leaf .leaf)
def threeTower : ℕ → RTree
  | 0 => threeBase
  | h+1 => .node (threeTower h) (threeTower h)
def fourTower : ℕ → RTree
  | 0 => fourBase
  | h+1 => .node (fourTower h) (fourTower h)

def BalancedAboveFour : RTree → Prop
  | .leaf => True
  | .node l r =>
      (8≤leaves l + leaves r → leaves l=leaves r) ∧
      BalancedAboveFour l ∧ BalancedAboveFour r

def threeBaseFlipped : RTree := .node (.node .leaf .leaf) .leaf
inductive ThreeExtremal : RTree → Prop
  | base_left : ThreeExtremal threeBase
  | base_right : ThreeExtremal threeBaseFlipped
  | fork {l r : RTree} (hl : ThreeExtremal l) (hr : ThreeExtremal r)
      (heq : leaves l=leaves r) : ThreeExtremal (.node l r)

end EvenFive

namespace EvenFiveChallenge
open EvenFive

theorem potential_split (a b : ℕ) :
    P (a+b) = P a + P b + cross a b + G a b := by
  sorry

theorem energy_telescope (t : RTree) : energy t = penalties t := by
  sorry

theorem gap_gt_size (a b : ℕ) (ha : 0<a) (hb : 0<b)
    (hab : a≠b) (hs : 5≤a+b) :
    (a+b : ℚ)/63 < G a b := by
  sorry

theorem energy_lower (t : RTree) : -(leaves t : ℚ)/63≤energy t := by
  sorry

theorem global_five_bound (t : RTree) :
    q5 t ≤ P (leaves t) + (leaves t : ℚ)/63 := by
  sorry

theorem power_four_bound (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    0≤energy t ∧ (energy t=0 ↔ BalancedAboveFour t) := by
  sorry

theorem energy_equality_iff_three_extremal (t : RTree) :
    energy t=-(leaves t:ℚ)/63 ↔ ThreeExtremal t := by
  sorry

theorem five_global_with_equality (t : RTree) :
    q5 t≤P (leaves t)+(leaves t:ℚ)/63 ∧
    (q5 t=P (leaves t)+(leaves t:ℚ)/63 ↔ ThreeExtremal t) := by
  sorry

theorem finite_even_tree_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=4*2^h) :
    q5 t≤q5 (fourTower h) ∧
    (q5 t=q5 (fourTower h) ↔ BalancedAboveFour t) := by
  sorry

theorem finite_even_tree_triple_power_two (h : ℕ) (t : RTree)
    (ht : leaves t=3*2^h) :
    q5 t≤q5 (threeTower h) ∧
    (q5 t=q5 (threeTower h) ↔ ThreeExtremal t) := by
  sorry

end EvenFiveChallenge
