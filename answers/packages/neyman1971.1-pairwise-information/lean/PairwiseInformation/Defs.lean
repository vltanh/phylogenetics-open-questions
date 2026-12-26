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

/-- Nonnegative category weights, including parameter-dependent zero probabilities. -/
def Nonnegative (p : Weights) : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e

/-- Disjoint nonzero supports; for nonnegative weights these are the positive supports. -/
def DisjointSupport (p q : Weights) : Prop :=
  p.a * q.a = 0 ∧ p.b * q.b = 0 ∧ p.c * q.c = 0 ∧
    p.d * q.d = 0 ∧ p.e * q.e = 0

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

/-- The fixed-length cross-product condition for two parameter values. -/
def CrossCompatibleAt (p q : Weights) (n : ℕ) : Prop :=
  ∀ x y, (summary x).n = n → summary x = summary y →
    likelihood p x * likelihood q y = likelihood q x * likelihood p y

def multinomialCoefficient (x : Counts) : ℝ :=
  (Nat.factorial (summary x).n : ℝ) /
    (Nat.factorial x.a * Nat.factorial x.b * Nat.factorial x.c *
      Nat.factorial x.d * Nat.factorial x.e)

def mass (p : Weights) (x : Counts) : ℝ := multinomialCoefficient x * likelihood p x

open scoped BigOperators

/-- Reconstruction from a pairwise summary and the all-equal count.
The final filter in `fibre` removes candidates with infeasible natural subtractions. -/
def reconstruct (s : Summary) (a : ℕ) : Counts :=
  ⟨a, s.n - s.d23 - a, s.n - s.d13 - a, s.n - s.d12 - a,
    s.d12 + s.d13 + s.d23 + 2 * a - 2 * s.n⟩

/-- Exact fibre enumeration using only n+1 candidates. -/
def fibre (s : Summary) : Finset Counts :=
  ((Finset.range (s.n + 1)).image (reconstruct s)).filter fun x => summary x = s

/-- Direct enumeration from the observed summary, including rejection of infeasible data. -/
def directFibre (s : Summary) : Finset Counts :=
  if max s.d12 (max s.d13 s.d23) ≤ s.n then
    (Finset.Icc (s.n - (s.d12 + s.d13 + s.d23) / 2)
      (s.n - max s.d12 (max s.d13 s.d23))).image (reconstruct s)
  else ∅

def conditional (p : Weights) (s : Summary) (x : Counts) : ℝ :=
  mass p x / ∑ y ∈ fibre s, mass p y

/-- Unnormalized one-dimensional exponential-family weights within a fibre. -/
def tiltWeight (p : Weights) (anchor x : Counts) : ℝ :=
  multinomialCoefficient x * Real.exp (((x.a : ℝ) - anchor.a) * contrast p)

noncomputable def threeSingletons (p : Weights) : ℝ := p.b * p.c * p.d

noncomputable def equalAndDifferent (p : Weights) : ℝ := p.a * p.e ^ 2

/-- The homogeneous cubic relation, expressed without division or logarithms. -/
def CubicCompatible (p q : Weights) : Prop :=
  threeSingletons p * equalAndDifferent q = threeSingletons q * equalAndDifferent p

/-- The five equality-pattern probabilities on a three-leaf symmetric star.
`k` is an alphabet size (the algebra also works for every real `k ≥ 3`). -/
def symmetricStar (k t : ℝ) : Weights where
  a := (1 + 3 * (k - 1) * t ^ 2 + (k - 1) * (k - 2) * t ^ 3) / k ^ 2
  b := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  c := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  d := (k - 1) * (1 - t) * (1 + t + (k - 2) * t ^ 2) / k ^ 2
  e := (k - 1) * (k - 2) * (1 - t) ^ 2 * (1 + 2 * t) / k ^ 2

/-- The general three-edge symmetric model; b denotes the first leaf being odd. -/
def symmetricTripod (k x y z : ℝ) : Weights :=
  let a := (1 + (k - 1) * (x * y + x * z + y * z) +
    (k - 1) * (k - 2) * x * y * z) / k ^ 2
  let b := (1 + (k - 1) * y * z) / k - a
  let c := (1 + (k - 1) * x * z) / k - a
  let d := (1 + (k - 1) * x * y) / k - a
  ⟨a, b, c, d, 1 - a - b - c - d⟩

/-- The first-edge derivative of the five tripod probabilities. -/
def tripodDerivativeFirst (k y z : ℝ) : Weights :=
  let a := (k - 1) * (y + z + (k - 2) * y * z) / k ^ 2
  let b := -a
  let c := (k - 1) * z / k - a
  let d := (k - 1) * y / k - a
  ⟨a, b, c, d, -a - b - c - d⟩

/-- The scalar coefficient of the missing count in any directional score. -/
def scoreContrast (p dp : Weights) : ℝ :=
  dp.a / p.a - dp.b / p.b - dp.c / p.c - dp.d / p.d + 2 * dp.e / p.e

/-- Directional multinomial log-likelihood score. -/
def score (p dp : Weights) (x : Counts) : ℝ :=
  x.a * (dp.a / p.a) + x.b * (dp.b / p.b) + x.c * (dp.c / p.c) +
    x.d * (dp.d / p.d) + x.e * (dp.e / p.e)

/-- An unnormalized covariance contribution. For a fibre of probability W,
this is W times its conditional covariance. -/
def rawInformation {α : Type*} (F : Finset α) (w u v : α → ℝ) : ℝ :=
  (∑ x ∈ F, w x * u x * v x) -
    (∑ x ∈ F, w x * u x) * (∑ x ∈ F, w x * v x) / (∑ x ∈ F, w x)

def rawVariance {α : Type*} (F : Finset α) (w f : α → ℝ) : ℝ :=
  (∑ x ∈ F, w x * f x ^ 2) - (∑ x ∈ F, w x * f x) ^ 2 / (∑ x ∈ F, w x)

def fullInformation (Ω : Finset Counts) (w : Counts → ℝ) (p dp dq : Weights) : ℝ :=
  ∑ x ∈ Ω, w x * score p dp x * score p dq x

def compressedInformation (Ω : Finset Counts) (w : Counts → ℝ) (p dp dq : Weights) : ℝ :=
  ∑ s ∈ Ω.image summary,
    (∑ x ∈ Ω with summary x = s, w x * score p dp x) *
    (∑ x ∈ Ω with summary x = s, w x * score p dq x) /
      (∑ x ∈ Ω with summary x = s, w x)

def missingCountVariance (Ω : Finset Counts) (w : Counts → ℝ) : ℝ :=
  ∑ s ∈ Ω.image summary,
    rawVariance (Ω.filter (fun x => summary x = s)) w (fun x => (x.a : ℝ))

end PairwiseInformation
