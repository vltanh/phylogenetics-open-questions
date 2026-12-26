import Mathlib

open scoped BigOperators

namespace HillClimbingTrap

abbrev Leaf := Fin 6
abbrev Pair := Fin 15
abbrev Edge := Fin 9
abbrev Topology := Fin 3 → ℕ

def leaves : Finset Leaf := Finset.univ

def maskSide (mask : ℕ) : Finset Leaf :=
  leaves.filter (fun a => mask.testBit a.val)

def maskCompatible (a b : ℕ) : Prop :=
  Disjoint (maskSide a) (maskSide b) ∨ maskSide a ⊆ maskSide b ∨ maskSide b ⊆ maskSide a

def valid (t : Topology) : Prop :=
  Function.Injective t ∧ (∀ i, t i < 32 ∧ 2 ≤ (maskSide (t i)).card ∧
    (maskSide (t i)).card ≤ 4) ∧ ∀ i j, maskCompatible (t i) (t j)

def displayed (t : Topology) (side : Finset Leaf) : Prop :=
  side.card = 1 ∨ (leaves \ side).card = 1 ∨
  ∃ i, side = maskSide (t i) ∨ side = leaves \ maskSide (t i)

def restricted (t : Topology) (retained side : Finset Leaf) : Prop :=
  2 ≤ side.card ∧ 2 ≤ (retained \ side).card ∧
  ∃ i, side = retained ∩ maskSide (t i) ∨ side = retained \ maskSide (t i)

/-- A TBR cut has the same two components in both trees.
    This definition uses sorted canonical internal split masks. -/
def tbr (t u : Topology) : Prop :=
  (∃ i, ∀ j, t i ≠ u j) ∧
  ∃ side, displayed t side ∧ displayed u side ∧
    (∀ a, restricted t side a ↔ restricted u side a) ∧
    ∀ a, restricted t (leaves \ side) a ↔ restricted u (leaves \ side) a

def trueTree : Topology := ![18, 19, 27]

def startTree : Topology := ![5, 7, 24]

def bestNeighbor : Topology := ![5, 7, 15]

def pairs (p : Pair) : Leaf × Leaf :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3),
    (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)] p

def weights (p : Pair) : ℝ :=
  ![300, 500, 1, 1, 200, 1, 500, 250, 1, 1, 400, 30, 175, 500, 5] p

def trueLengths (e : Edge) : ℝ :=
  ![1, 1, 2, 10, 10, 10, 10, 10, 10] e

def edgeMask (t : Topology) (e : Edge) : ℕ :=
  if h : e.val < 3 then t ⟨e.val, h⟩ else 2 ^ (e.val - 3)

def incidence (t : Topology) (p : Pair) (e : Edge) : ℝ :=
  if (edgeMask t e).testBit (pairs p).1.val ≠
    (edgeMask t e).testBit (pairs p).2.val then 1 else 0

def fitted (t : Topology) (x : Edge → ℝ) (p : Pair) : ℝ :=
  ∑ e, incidence t p e * x e

def trueDistances : Pair → ℝ := fitted trueTree trueLengths

def loss (t : Topology) (d : Pair → ℝ) (x : Edge → ℝ) : ℝ :=
  ∑ p, weights p * (fitted t x p - d p) ^ 2

def scoreSet (t : Topology) (d : Pair → ℝ) : Set ℝ :=
  {r | ∃ x : Edge → ℝ, (∀ e, 0 ≤ x e) ∧ r = loss t d x}

def halfGradient (t : Topology) (d : Pair → ℝ) (x : Edge → ℝ) (e : Edge) : ℝ :=
  ∑ p, weights p * incidence t p e * (fitted t x p - d p)

end HillClimbingTrap
