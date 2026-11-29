import FixedK80.Probability
import FixedK80.HKY

set_option autoImplicit false
open MeasureTheory

namespace FixedK80Challenge
open FixedK80

theorem local_max_log_bracket {m B C s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : 0 < B) (hC : 0 < C) (hmax : IsLocalMax (logLikelihood m B C) s) :
    min (-Real.log B) (-Real.log C/m) ≤ s ∧
    s ≤ max (-Real.log B) (-Real.log C/m) := by
  exact FixedK80.local_max_log_bracket hm hs hB hC hmax

theorem finite_laplace_lower {ι : Type*} [Fintype ι] (M : RateMixture ι) (a t : ℝ) :
    Real.exp (-a*t) ≤ laplace M a t := by
  exact FixedK80.finite_laplace_lower M a t

theorem mixture_score_negative {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t) (hst : t < s) :
    score m (slow s) (fast m s) (laplace M 1 t) (laplace M m t) < 0 := by
  exact FixedK80.mixture_score_negative M hm ht hst

theorem global_max_no_overestimate {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → mixtureLikelihood M m t x ≤ mixtureLikelihood M m t s) : s ≤ t := by
  exact FixedK80.global_max_no_overestimate M hm ht hmax

theorem probability_laplace_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) ≤ probabilityLaplace M a t := by
  exact FixedK80.probability_laplace_lower M ha ht

theorem probability_global_max_no_overestimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t s : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → probabilityLikelihood M m t x ≤ probabilityLikelihood M m t s) :
    s ≤ t := by
  exact FixedK80.probability_global_max_no_overestimate M hm ht hmax

theorem probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, transition m (t*M.rate ω) i j ∂μ) =
      kernel (probabilityLaplace M 1 t) (probabilityLaplace M m t) i j := by
  exact FixedK80.probability_mixture_kernel M hm ht i j


theorem tn93_probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, FixedHKY.transition P (t*M.rate ω) i j ∂μ) =
      FixedHKY.kernel P (probabilityLaplace M 1 t) (probabilityLaplace M P.aR t)
        (probabilityLaplace M P.aY t) i j := by
  exact FixedHKY.probability_mixture_kernel P M ht i j

theorem tn93_population_local_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : IsLocalMax (FixedHKY.populationLikelihood P M t) s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  exact FixedHKY.population_local_max_bound P M ht hs hmax

theorem tn93_population_global_max_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : FixedHKY.Parameters) (M : ProbabilityRateLaw Ω μ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s)
    (hmax : ∀ u, 0 < u →
      FixedHKY.populationLikelihood P M t u ≤ FixedHKY.populationLikelihood P M t s) :
    s ≤ -Real.log (probabilityLaplace M 1 t) ∧
      -Real.log (probabilityLaplace M 1 t) ≤ t := by
  exact FixedHKY.population_global_max_bound P M ht hs hmax

theorem hky_generator_off_diagonal (p x y κ : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hκ : 1 ≤ κ)
    (i j : Fin 4) (hij : i ≠ j) :
    FixedHKY.generator (FixedHKY.ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) i j =
      (if (i.val < 2 ↔ j.val < 2) then κ else 1) *
        FixedHKY.stationary (FixedHKY.ofHKY p x y κ hp hp1 hx hx1 hy hy1 hκ) j := by
  exact FixedHKY.hky_generator_off_diagonal p x y κ hp hp1 hx hx1 hy hy1 hκ i j hij

end FixedK80Challenge
