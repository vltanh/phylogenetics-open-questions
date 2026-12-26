import Mathlib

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

end EvenFive
