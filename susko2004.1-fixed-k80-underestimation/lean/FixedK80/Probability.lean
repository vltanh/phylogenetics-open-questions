import FixedK80.Model
import FixedK80.Laplace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace FixedK80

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
