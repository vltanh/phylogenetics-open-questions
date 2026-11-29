import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Convert
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
noncomputable section
namespace FixedK80

/-- A finite mean-one site-rate law. Zero rates and zero weights are allowed. -/
structure RateMixture (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  rate : ι → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  rate_nonneg : ∀ i, 0 ≤ rate i
  weight_sum : ∑ i, weight i = 1
  mean_one : ∑ i, weight i * rate i = 1

def laplace {ι : Type*} [Fintype ι] (M : RateMixture ι) (a t : ℝ) : ℝ :=
  ∑ i, M.weight i * Real.exp (-a * t * M.rate i)

def slow (s : ℝ) : ℝ := Real.exp (-s)
def fast (m s : ℝ) : ℝ := Real.exp (-m * s)

/-- Population pairwise log likelihood, apart from the constant root-frequency term. -/
def logLikelihood (m B C s : ℝ) : ℝ :=
  (1 + B + 2*C)/4 * Real.log ((1 + slow s + 2*fast m s)/4) +
  (1 + B - 2*C)/4 * Real.log ((1 + slow s - 2*fast m s)/4) +
  (1-B)/2 * Real.log ((1-slow s)/4)

def score (m b c B C : ℝ) : ℝ :=
  ((1+B+2*C)*(-b-2*m*c)/(1+b+2*c) +
   (1+B-2*C)*(-b+2*m*c)/(1+b-2*c) +
   2*(1-B)*b/(1-b))/4

def slowCoefficient (m b c : ℝ) : ℝ :=
  (2*c^2*(m*(1-b)+b)-b*(1+b)) / ((1-b)*((1+b)^2-4*c^2))

def fastCoefficient (m b c : ℝ) : ℝ :=
  2*c*(b-m*(1+b)) / ((1+b)^2-4*c^2)

def mixtureLikelihood {ι : Type*} [Fintype ι] (M : RateMixture ι) (m t s : ℝ) : ℝ :=
  logLikelihood m (laplace M 1 t) (laplace M m t) s

end FixedK80
