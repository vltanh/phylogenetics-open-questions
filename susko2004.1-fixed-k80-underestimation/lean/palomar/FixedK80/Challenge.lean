/- Standalone challenge; the only intentional proof holes in this package. -/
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
open MeasureTheory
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


/-- The explicit four-state K80 transition matrix in its two spectral coordinates.
States 0,1 form one transition pair, and states 2,3 the other. -/
def kernel (b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1+b+2*c)/4, (1+b-2*c)/4, (1-b)/4, (1-b)/4;
     (1+b-2*c)/4, (1+b+2*c)/4, (1-b)/4, (1-b)/4;
     (1-b)/4, (1-b)/4, (1+b+2*c)/4, (1+b-2*c)/4;
     (1-b)/4, (1-b)/4, (1+b-2*c)/4, (1+b+2*c)/4]

def transition (m s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := kernel (slow s) (fast m s)

/-- An arbitrary nonnegative rate variable of finite mean one on a probability space. -/
structure ProbabilityRateLaw (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  rate : Ω → ℝ
  nonneg : ∀ᵐ ω ∂μ, 0 ≤ rate ω
  integrable : Integrable rate μ
  mean_one : (∫ ω, rate ω ∂μ) = 1

def probabilityLaplace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : ProbabilityRateLaw Ω μ) (a t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-a*t*M.rate ω) ∂μ

def probabilityLikelihood {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : ProbabilityRateLaw Ω μ) (m t s : ℝ) : ℝ :=
  logLikelihood m (probabilityLaplace M 1 t) (probabilityLaplace M m t) s

end FixedK80

namespace FixedK80Challenge
open FixedK80

theorem local_max_log_bracket {m B C s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : 0 < B) (hC : 0 < C) (hmax : IsLocalMax (logLikelihood m B C) s) :
    min (-Real.log B) (-Real.log C/m) ≤ s ∧
    s ≤ max (-Real.log B) (-Real.log C/m) := by
  sorry

theorem finite_laplace_lower {ι : Type*} [Fintype ι] (M : RateMixture ι) (a t : ℝ) :
    Real.exp (-a*t) ≤ laplace M a t := by
  sorry

theorem mixture_score_negative {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t) (hst : t < s) :
    score m (slow s) (fast m s) (laplace M 1 t) (laplace M m t) < 0 := by
  sorry

theorem global_max_no_overestimate {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → mixtureLikelihood M m t x ≤ mixtureLikelihood M m t s) : s ≤ t := by
  sorry

theorem probability_laplace_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) ≤ probabilityLaplace M a t := by
  sorry

theorem probability_global_max_no_overestimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t s : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → probabilityLikelihood M m t x ≤ probabilityLikelihood M m t s) :
    s ≤ t := by
  sorry

theorem probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, transition m (t*M.rate ω) i j ∂μ) =
      kernel (probabilityLaplace M 1 t) (probabilityLaplace M m t) i j := by
  sorry

end FixedK80Challenge
