import Mathlib

noncomputable section

set_option autoImplicit false

namespace CfnCritical

inductive Topology
  | t1 | t2 | t3
  deriving DecidableEq

abbrev Leaf := Fin 4
abbrev Pattern := Fin 8
abbrev Distribution := Pattern → ℝ

def side : Topology → Leaf → Bool
  | .t1, i => i == 0 || i == 1
  | .t2, i => i == 0 || i == 2
  | .t3, i => i == 0 || i == 3

def leafState (y : Pattern) (i : Leaf) : Bool :=
  i != 0 && y.val.testBit (i.val - 1)

def pairSign (y : Pattern) (i j : Leaf) : ℝ :=
  if leafState y i = leafState y j then 1 else -1

noncomputable def fourSign (y : Pattern) : ℝ :=
  ∏ i : Leaf, if leafState y i then -1 else 1

def pairEntry (tree : Topology) (p : Leaf → ℝ) (t : ℝ) (i j : Leaf) : ℝ :=
  p i * p j * (if side tree i = side tree j then 1 else t)

noncomputable def model (tree : Topology) (p : Leaf → ℝ) (t : ℝ) : Distribution :=
  fun y => (1 + pairSign y 0 1 * pairEntry tree p t 0 1 +
    pairSign y 2 3 * pairEntry tree p t 2 3 +
    pairSign y 0 2 * pairEntry tree p t 0 2 +
    pairSign y 1 3 * pairEntry tree p t 1 3 +
    pairSign y 0 3 * pairEntry tree p t 0 3 +
    pairSign y 1 2 * pairEntry tree p t 1 2 +
    fourSign y * ∏ i : Leaf, p i) / 8

def energy (C : ℝ) : ℝ := (1 - 2 * C)^2

def dispersion (x : ℝ) : ℝ := 4 * x^2

def criticalAlpha (C x : ℝ) : ℝ := dispersion x / (energy C + dispersion x)

noncomputable def mixture (C x a : ℝ) : Distribution :=
  let lo := 1 - 2 * (C + x)
  let hi := 1 - 2 * (C - x)
  let first : Leaf → ℝ := fun i => if i = 0 ∨ i = 3 then lo else hi
  let second : Leaf → ℝ := fun i => if i = 0 ∨ i = 3 then hi else lo
  fun y => (model .t1 first (1 - 2 * a) y + model .t1 second (1 - 2 * a) y) / 2

noncomputable def moment (D : Distribution) (i j : Leaf) : ℝ :=
  ∑ y, D y * pairSign y i j

noncomputable def fourthMoment (D : Distribution) : ℝ :=
  ∑ y, D y * fourSign y

noncomputable def score (D Q : Distribution) : ℝ :=
  ∑ y, D y * Real.log (Q y)

def validEdges (p : Leaf → ℝ) (t : ℝ) : Prop :=
  (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1

noncomputable def optimum (D : Distribution) (tree : Topology) : ℝ :=
  sSup {r | ∃ (p : Leaf → ℝ) (t : ℝ), validEdges p t ∧
    (∀ y, 0 < model tree p t y) ∧ r = score D (model tree p t)}

noncomputable def difference (C x a : ℝ) : ℝ :=
  optimum (mixture C x a) .t1 - optimum (mixture C x a) .t3

def rate (C x : ℝ) : Prop :=
  0 < C ∧ C < 1 / 2 ∧ 0 < x ∧ x < min C (1 / 2 - C)

def pConstant (v : ℝ) : ℝ := (1 + 6 * v + v^2) / 8
def pSingleton (v : ℝ) : ℝ := (1 - v^2) / 8
def pSplit (v : ℝ) : ℝ := (1 - v)^2 / 8

def nuisanceSquare (v : ℝ) : ℝ :=
  ((3 + v) / (16 * pConstant v) + (1 - v) / (16 * pSplit v))^2 /
    ((3 + v)^2 / (16 * pConstant v) + 3 * (1 - v)^2 / (16 * pSplit v) +
      4 * v^2 / (16 * pSingleton v))

def diagonal (v : ℝ) : ℝ :=
  (1 / pConstant v + 3 / pSplit v) / 16 - nuisanceSquare v

def offDiagonal (v : ℝ) : ℝ :=
  (1 / pConstant v - 1 / pSplit v) / 16 - nuisanceSquare v

def lambdaOne (v d o beta : ℝ) : ℝ :=
  -2 * v * ((-2 * v * beta) * (d + o) + (2 - 2 * v * beta) * (d + o))

def lambdaThree (v d o beta : ℝ) : ℝ :=
  -2 * v * ((-2 * v * beta) * (d + o) + (2 - 2 * v * beta) * (2 * o))

noncomputable def profile (v d o beta : ℝ) : ℝ :=
  ((max 0 (lambdaOne v d o beta))^2 - (max 0 (lambdaThree v d o beta))^2) /
    (16 * v^2 * (d + o))

end CfnCritical
