import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Convert
import Mathlib.Topology.Order.OrderClosed

/-! Five equality-pattern categories of three aligned taxa. -/
noncomputable section

namespace PairwiseInformation

/-- Counts: all equal; only taxon 1, 2 or 3 different; all different. -/
@[ext] structure Counts where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

@[ext] structure Summary where
  n : ℕ
  d12 : ℕ
  d13 : ℕ
  d23 : ℕ
  deriving DecidableEq, Repr

def summary (x : Counts) : Summary :=
  ⟨x.a + x.b + x.c + x.d + x.e,
   x.b + x.c + x.e, x.b + x.d + x.e, x.c + x.d + x.e⟩

/-- Category probabilities or positive unnormalized weights. -/
@[ext] structure Weights where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def Positive (p : Weights) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e

def likelihood (p : Weights) (x : Counts) : ℝ :=
  p.a ^ x.a * p.b ^ x.b * p.c ^ x.c * p.d ^ x.d * p.e ^ x.e

def logLikelihood (p : Weights) (x : Counts) : ℝ :=
  x.a * Real.log p.a + x.b * Real.log p.b + x.c * Real.log p.c +
  x.d * Real.log p.d + x.e * Real.log p.e

def contrast (p : Weights) : ℝ :=
  Real.log p.a - Real.log p.b - Real.log p.c - Real.log p.d + 2 * Real.log p.e

def odds (p : Weights) : ℝ := p.a * p.e ^ 2 / (p.b * p.c * p.d)

/-- Equality of likelihood ratios within every fixed-summary fibre at length n.
For positive finite experiments this is the usual sufficiency criterion. -/
def RatioSufficientAt {Θ : Type*} (p : Θ → Weights) (n : ℕ) : Prop :=
  ∀ θ η x y, (summary x).n = n → summary x = summary y →
    likelihood (p θ) x * likelihood (p η) y =
      likelihood (p η) x * likelihood (p θ) y

def multinomialCoefficient (x : Counts) : ℝ :=
  (Nat.factorial (summary x).n : ℝ) /
    (Nat.factorial x.a * Nat.factorial x.b * Nat.factorial x.c *
      Nat.factorial x.d * Nat.factorial x.e)

def mass (p : Weights) (x : Counts) : ℝ := multinomialCoefficient x * likelihood p x

end PairwiseInformation
