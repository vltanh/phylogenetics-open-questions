import Mathlib

/-!
The primitive unlabelled rooted binary tree datatype. Child order is retained
for structural recursion, but all quantitative statements are symmetric under
swapping the children.
-/
namespace EvenFive

inductive RTree where
  | leaf : RTree
  | node (left right : RTree) : RTree
  deriving DecidableEq, Repr

open RTree

@[simp] def leaves : RTree → ℕ
  | .leaf => 1
  | .node l r => leaves l + leaves r

@[simp] theorem leaves_pos (t : RTree) : 0 < leaves t := by
  induction t with
  | leaf => simp [leaves]
  | node l r hl hr => simp only [leaves]; omega

def c2 (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) / 2
def c3 (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6

def cross (a b : ℕ) : ℚ := c2 a * c3 b + c3 a * c2 b

/-- Recursive form of the exact E₅ inducing-leaf-set count. -/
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

@[simp] theorem P_one : P 1 = 0 := by norm_num [P]
@[simp] theorem P_two : P 2 = 0 := by norm_num [P]
@[simp] theorem P_three : P 3 = -(1/21 : ℚ) := by norm_num [P]
@[simp] theorem P_four : P 4 = 0 := by norm_num [P]
@[simp] theorem G_equal (a : ℕ) : G a a = 0 := by simp [G]

/-- Universal polynomial split identity. -/
theorem potential_split (a b : ℕ) :
    P (a+b) = P a + P b + cross a b + G a b := by
  unfold P cross c2 c3 G
  push_cast
  ring

theorem energy_split (l r : RTree) :
    energy (.node l r) = energy l + energy r + G (leaves l) (leaves r) := by
  simp only [energy, leaves, q5]
  rw [potential_split]
  ring

def penalties : RTree → ℚ
  | .leaf => 0
  | .node l r => penalties l + penalties r + G (leaves l) (leaves r)

theorem energy_telescope (t : RTree) : energy t = penalties t := by
  induction t with
  | leaf => simp [energy, penalties, P, q5]
  | node l r hl hr =>
      rw [energy_split, hl, hr]
      rfl

def threeBase : RTree := .node .leaf (.node .leaf .leaf)
def fourBase : RTree := .node (.node .leaf .leaf) (.node .leaf .leaf)

def threeTower : ℕ → RTree
  | 0 => threeBase
  | h+1 => .node (threeTower h) (threeTower h)

def fourTower : ℕ → RTree
  | 0 => fourBase
  | h+1 => .node (fourTower h) (fourTower h)

@[simp] theorem threeBase_leaves : leaves threeBase = 3 := by decide
@[simp] theorem fourBase_leaves : leaves fourBase = 4 := by decide

theorem threeTower_leaves (h : ℕ) : leaves (threeTower h)=3*2^h := by
  induction h with
  | zero => norm_num [threeTower, threeBase]
  | succ h ih => simp [threeTower, ih, pow_succ]; omega

theorem fourTower_leaves (h : ℕ) : leaves (fourTower h)=4*2^h := by
  induction h with
  | zero => norm_num [fourTower, fourBase]
  | succ h ih => simp [fourTower, ih, pow_succ]; omega

end EvenFive
