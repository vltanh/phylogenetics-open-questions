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

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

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

open FixedK80
namespace FixedHKY

/-- TN93 parameters: positive base frequencies, with both transition exchangeabilities
at least the normalized transversion exchangeability. -/
structure Parameters where
  p : ℝ
  x : ℝ
  y : ℝ
  aR : ℝ
  aY : ℝ
  p_pos : 0 < p
  p_lt_one : p < 1
  x_pos : 0 < x
  x_lt_one : x < 1
  y_pos : 0 < y
  y_lt_one : y < 1
  aR_ge_one : 1 ≤ aR
  aY_ge_one : 1 ≤ aY

def mass (p b : ℝ) : ℝ := p+(1-p)*b

def stationary (P : Parameters) : Fin 4 → ℝ :=
  ![P.p*P.x, P.p*(1-P.x), (1-P.p)*P.y, (1-P.p)*(1-P.y)]

def kernel (P : Parameters) (b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![P.x*mass P.p b+(1-P.x)*c, (1-P.x)*(mass P.p b-c),
       ((1-P.p)*P.y)*(1-b), ((1-P.p)*(1-P.y))*(1-b);
     P.x*(mass P.p b-c), (1-P.x)*mass P.p b+P.x*c,
       ((1-P.p)*P.y)*(1-b), ((1-P.p)*(1-P.y))*(1-b);
     (P.p*P.x)*(1-b), (P.p*(1-P.x))*(1-b),
       P.y*mass (1-P.p) b+(1-P.y)*d, (1-P.y)*(mass (1-P.p) b-d);
     (P.p*P.x)*(1-b), (P.p*(1-P.x))*(1-b),
       P.y*(mass (1-P.p) b-d), (1-P.y)*mass (1-P.p) b+P.y*d]

def velocity (P : Parameters) (db dc dd : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![P.x*((1-P.p)*db)+(1-P.x)*dc, (1-P.x)*((1-P.p)*db-dc),
       ((1-P.p)*P.y)*(-db), ((1-P.p)*(1-P.y))*(-db);
     P.x*((1-P.p)*db-dc), (1-P.x)*((1-P.p)*db)+P.x*dc,
       ((1-P.p)*P.y)*(-db), ((1-P.p)*(1-P.y))*(-db);
     (P.p*P.x)*(-db), (P.p*(1-P.x))*(-db),
       P.y*(P.p*db)+(1-P.y)*dd, (1-P.y)*(P.p*db-dd);
     (P.p*P.x)*(-db), (P.p*(1-P.x))*(-db),
       P.y*(P.p*db-dd), (1-P.y)*(P.p*db)+P.y*dd]

def transition (P : Parameters) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  kernel P (slow s) (fast P.aR s) (fast P.aY s)

def pairLikelihood (P : Parameters) (B C D s : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    stationary P i * kernel P B C D i j * Real.log (transition P s i j)

def matrixScore (P : Parameters) (B C D s : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, stationary P i * kernel P B C D i j *
    (velocity P (-slow s) (-P.aR*fast P.aR s) (-P.aY*fast P.aY s) i j /
      transition P s i j)

def binaryScore (x Z z : ℝ) : ℝ :=
  x*(1-x)*((x+(1-x)*Z)/(x+(1-x)*z) +
    ((1-x)+x*Z)/((1-x)+x*z) - 2*(1-Z)/(1-z))

def binaryCoefficient (x z : ℝ) : ℝ :=
  x*(1-x)*((1-x)/(x+(1-x)*z) + x/((1-x)+x*z) + 2/(1-z))

def blockScore (p x z Z c C dz dc : ℝ) : ℝ :=
  p*x*(x*Z+(1-x)*C)*((x*dz+(1-x)*dc)/(x*z+(1-x)*c)) +
  p*(1-x)*((1-x)*Z+x*C)*(((1-x)*dz+x*dc)/((1-x)*z+x*c)) +
  2*p*x*(1-x)*(Z-C)*((dz-dc)/(z-c))

def directScore (P : Parameters) (B C D s : ℝ) : ℝ :=
  blockScore P.p P.x (mass P.p (slow s)) (mass P.p B) (fast P.aR s) C
    ((1-P.p)*(-slow s)) (-P.aR*fast P.aR s) +
  blockScore (1-P.p) P.y (mass (1-P.p) (slow s)) (mass (1-P.p) B) (fast P.aY s) D
    (P.p*(-slow s)) (-P.aY*fast P.aY s) +
  2*P.p*(1-P.p)*(1-B)*(slow s/(1-slow s))

def conditionalCorrelation (p a s : ℝ) : ℝ :=
  fast a s / mass p (slow s)

def conditionalVelocity (p a s : ℝ) : ℝ :=
  fast a s * (-a*mass p (slow s)+(1-p)*slow s) / (mass p (slow s))^2

def channelScore (P : Parameters) (B C D s : ℝ) : ℝ :=
  (-slow s)*binaryScore P.p B (slow s) +
  P.p*mass P.p B*conditionalVelocity P.p P.aR s*
    binaryScore P.x (C/mass P.p B) (conditionalCorrelation P.p P.aR s) +
  (1-P.p)*mass (1-P.p) B*conditionalVelocity (1-P.p) P.aY s*
    binaryScore P.y (D/mass (1-P.p) B) (conditionalCorrelation (1-P.p) P.aY s)

def populationLikelihood {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Parameters) (M : ProbabilityRateLaw Ω μ) (t s : ℝ) : ℝ :=
  pairLikelihood P (probabilityLaplace M 1 t) (probabilityLaplace M P.aR t)
    (probabilityLaplace M P.aY t) s


def generator (P : Parameters) : Matrix (Fin 4) (Fin 4) ℝ :=
  velocity P (-1) (-P.aR) (-P.aY)

def exchangeability (P : Parameters) (i j : Fin 4) : ℝ :=
  if i.val < 2 ∧ j.val < 2 then (P.aR-(1-P.p))/P.p
  else if 2 ≤ i.val ∧ 2 ≤ j.val then (P.aY-P.p)/(1-P.p)
  else 1

def expectedSubstitutionRate (P : Parameters) : ℝ :=
  -(∑ i : Fin 4, stationary P i*generator P i i)

def ofHKY (p x y κ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (hκ : 1 ≤ κ) : Parameters where
  p := p
  x := x
  y := y
  aR := 1+(κ-1)*p
  aY := 1+(κ-1)*(1-p)
  p_pos := hp
  p_lt_one := hp1
  x_pos := hx
  x_lt_one := hx1
  y_pos := hy
  y_lt_one := hy1
  aR_ge_one := by nlinarith [mul_nonneg (sub_nonneg.mpr hκ) hp.le]
  aY_ge_one := by nlinarith [mul_nonneg (sub_nonneg.mpr hκ) (sub_pos.mpr hp1).le]

end FixedHKY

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


theorem tn93_probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, FixedHKY.transition P (t*M.rate ω) i j ∂μ) =
      FixedHKY.kernel P (probabilityLaplace M 1 t) (probabilityLaplace M P.aR t)
        (probabilityLaplace M P.aY t) i j := by
  sorry

theorem tn93_population_local_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : IsLocalMax (FixedHKY.populationLikelihood P M t) s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  sorry

theorem tn93_population_global_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : ∀ u, 0 < u →
      FixedHKY.populationLikelihood P M t u ≤ FixedHKY.populationLikelihood P M t s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  sorry

theorem hky_generator_off_diagonal (p x y κ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hκ : 1 ≤ κ)
    (i j : Fin 4) (hij : i ≠ j) :
    FixedHKY.generator (FixedHKY.ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) i j =
      (if (i.val < 2 ↔ j.val < 2) then κ else 1) *
        FixedHKY.stationary (FixedHKY.ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) j := by
  sorry

end FixedK80Challenge
