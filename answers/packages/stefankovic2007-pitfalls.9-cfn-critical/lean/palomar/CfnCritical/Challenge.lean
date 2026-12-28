import Mathlib

noncomputable section

set_option autoImplicit false

namespace CfnCriticalChallenge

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


theorem mixture_moments (C x a : ℝ) :
    let P := mixture C x a
    let A := energy C - dispersion x
    let B := energy C + dispersion x
    let t := 1 - 2 * a
    moment P 0 1 = A ∧ moment P 2 3 = A ∧
      moment P 0 2 = t * A ∧ moment P 1 3 = t * A ∧
      moment P 0 3 = t * B ∧ moment P 1 2 = t * B ∧ fourthMoment P = A^2 := by
  sorry

theorem third_invariant (p : Leaf → ℝ) (t : ℝ) :
    let Q := model .t3 p t
    moment Q 0 1 * moment Q 2 3 = moment Q 0 2 * moment Q 1 3 := by
  sorry

theorem swap_equality (C x : ℝ) (hr : rate C x) :
    difference C x (criticalAlpha C x) = 0 := by
  sorry

theorem outside_star_scale (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ M x₀ : ℝ, 0 < M ∧ 0 < x₀ ∧ ∀ x a : ℝ,
      rate C x → x < x₀ → M * dispersion x ≤ a → a ≤ 1 / 2 →
        0 < difference C x a := by
  sorry

theorem normal_profile_sign (v d o beta : ℝ)
    (hv : 0 < v) (hd : 0 < d + o) (ho : o < 0) (hbeta : 0 ≤ beta) :
    (profile v d o beta < 0 ↔ beta < 1 / v) ∧
      (profile v d o beta = 0 ↔ beta = 1 / v) ∧
      (0 < profile v d o beta ↔ 1 / v < beta) := by
  sorry

theorem bounded_profile_error (C M : ℝ) (hC : 0 < C ∧ C < 1 / 2) (hM : 0 < M) :
    ∃ K x₀ : ℝ, 0 ≤ K ∧ 0 < x₀ ∧ ∀ x beta : ℝ,
      rate C x → x < x₀ → 0 ≤ beta → beta ≤ M →
      let z := dispersion x
      let v := energy C
      |difference C x (beta * z) - z^2 * profile v (diagonal v) (offDiagonal v) beta| ≤
        K * z^3 := by
  sorry

theorem local_profile_increasing (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ width x₀ : ℝ, 0 < width ∧ 0 < x₀ ∧ ∀ x : ℝ,
      rate C x → x < x₀ →
      StrictMonoOn (fun beta => difference C x (beta * dispersion x))
        (Set.Icc (1 / energy C - width) (1 / energy C + width)) := by
  sorry

theorem unique_crossing (C : ℝ) (hC : 0 < C ∧ C < 1 / 2) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x a : ℝ, rate C x → x < x₀ → 0 ≤ a → a ≤ 1 / 2 →
      (difference C x a < 0 ↔ a < criticalAlpha C x) ∧
        (difference C x a = 0 ↔ a = criticalAlpha C x) ∧
        (0 < difference C x a ↔ criticalAlpha C x < a) := by
  sorry

end CfnCriticalChallenge
