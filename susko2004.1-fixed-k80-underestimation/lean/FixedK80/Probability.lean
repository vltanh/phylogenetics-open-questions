import FixedK80.Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace FixedK80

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

lemma probability_laplace_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Integrable (fun ω => Real.exp (-a*t*M.rate ω)) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact Real.continuous_exp.comp_aestronglyMeasurable
      (M.integrable.const_mul (-a*t)).aestronglyMeasurable
  · filter_upwards [M.nonneg] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    have h := mul_nonneg (mul_nonneg ha ht) hω
    nlinarith

/-- Jensen's lower bound for every probability law with nonnegative rates and mean one. -/
theorem probability_laplace_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) ≤ probabilityLaplace M a t := by
  have hleft : Integrable
      (fun ω => Real.exp (-a*t)*(1+a*t) -
        (Real.exp (-a*t)*(a*t))*M.rate ω) μ :=
    (integrable_const _).sub (M.integrable.const_mul _)
  have hpoint (ω : Ω) :
      Real.exp (-a*t)*(1+a*t) - (Real.exp (-a*t)*(a*t))*M.rate ω ≤
        Real.exp (-a*t*M.rate ω) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-a*t*M.rate ω+a*t)) (le_of_lt (Real.exp_pos (-a*t)))
    have he : Real.exp (-a*t)*Real.exp (-a*t*M.rate ω+a*t) =
        Real.exp (-a*t*M.rate ω) := by rw [← Real.exp_add]; congr 1 <;> ring
    rw [he] at h
    convert h using 1 <;> ring
  have h := integral_mono_ae hleft (probability_laplace_integrable M ha ht)
    (Filter.Eventually.of_forall hpoint)
  have he : (∫ ω, Real.exp (-a*t)*(1+a*t) -
      (Real.exp (-a*t)*(a*t))*M.rate ω ∂μ) = Real.exp (-a*t) := by
    rw [integral_sub (integrable_const _) (M.integrable.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul (Real.exp (-a*t)*(a*t)) M.rate, M.mean_one]
    ring
  rw [he] at h
  exact h

theorem probability_score_negative {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t s : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 < t) (hst : t < s) :
    score m (slow s) (fast m s) (probabilityLaplace M 1 t)
      (probabilityLaplace M m t) < 0 := by
  apply score_negative hm (lt_trans ht hst)
  · calc
      slow s ≤ Real.exp (-1*t) := by
        unfold slow
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ probabilityLaplace M 1 t := probability_laplace_lower M (by norm_num) ht.le
  · calc
      fast m s < Real.exp (-m*t) := by
        unfold fast
        apply Real.exp_lt_exp.mpr
        have hmt := mul_lt_mul_of_pos_left hst (by linarith : 0 < m)
        nlinarith
      _ ≤ probabilityLaplace M m t := probability_laplace_lower M (by linarith) ht.le

theorem probability_local_max_no_overestimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t s : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : IsLocalMax (probabilityLikelihood M m t) s) : s ≤ t := by
  by_contra h
  have hst := lt_of_not_ge h
  have hd : HasDerivAt (probabilityLikelihood M m t)
      (score m (slow s) (fast m s) (probabilityLaplace M 1 t)
        (probabilityLaplace M m t)) s :=
    likelihood_hasDerivAt _ _ hm (lt_trans ht hst)
  have hz := hmax.hasDerivAt_eq_zero hd
  have hn := probability_score_negative M hm ht hst
  linarith

theorem probability_global_max_no_overestimate {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t s : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → probabilityLikelihood M m t x ≤ probabilityLikelihood M m t s) :
    s ≤ t := by
  by_contra h
  have hst := lt_of_not_ge h
  have hs := lt_trans ht hst
  have hlocal : IsLocalMax (probabilityLikelihood M m t) s := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hmax x hx
  exact h (probability_local_max_no_overestimate M hm ht hlocal)

/-- Integrating the actual transition probabilities gives the Laplace-coordinate kernel. -/
theorem probability_mixture_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ProbabilityRateLaw Ω μ) {m t : ℝ}
    (hm : 1/2 ≤ m) (ht : 0 ≤ t) (i j : Fin 4) :
    (∫ ω, transition m (t*M.rate ω) i j ∂μ) =
      kernel (probabilityLaplace M 1 t) (probabilityLaplace M m t) i j := by
  have hb : Integrable (fun ω => slow (t*M.rate ω)) μ := by
    simpa only [slow, neg_mul, neg_one_mul, one_mul, mul_assoc] using
      probability_laplace_integrable M (a := 1) (by norm_num) ht
  have hc : Integrable (fun ω => fast m (t*M.rate ω)) μ := by
    simpa only [fast, neg_mul, mul_assoc] using
      probability_laplace_integrable M (a := m) (by linarith) ht
  have hbInt : (∫ ω, slow (t*M.rate ω) ∂μ) = probabilityLaplace M 1 t := by
    simp only [probabilityLaplace, slow, neg_mul, neg_one_mul, one_mul, mul_assoc]
  have hcInt : (∫ ω, fast m (t*M.rate ω) ∂μ) = probabilityLaplace M m t := by
    simp only [probabilityLaplace, fast, neg_mul, mul_assoc]
  have hmix (a d e : ℝ) :
      (∫ ω, (a+d*slow (t*M.rate ω)+e*fast m (t*M.rate ω))/4 ∂μ) =
        (a+d*probabilityLaplace M 1 t+e*probabilityLaplace M m t)/4 := by
    have hab : Integrable (fun ω => a+d*slow (t*M.rate ω)) μ :=
      (integrable_const a).add (hb.const_mul d)
    rw [integral_div, integral_add hab (hc.const_mul e),
      integral_add (integrable_const a) (hb.const_mul d),
      integral_const_mul d (fun ω => slow (t*M.rate ω)),
      integral_const_mul e (fun ω => fast m (t*M.rate ω)), hbInt, hcInt]
    simp only [integral_const, probReal_univ, one_smul]
  have ha := hmix 1 1 2
  have hd := hmix 1 1 (-2)
  have hv := hmix 1 (-1) 0
  simp only [one_mul, neg_one_mul, neg_mul, zero_mul, add_zero, ← sub_eq_add_neg] at ha hd hv
  fin_cases i <;> fin_cases j <;> dsimp [transition, kernel] <;>
    first | exact ha | exact hd | exact hv

end FixedK80
