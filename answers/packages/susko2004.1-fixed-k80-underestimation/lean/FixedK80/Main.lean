import FixedK80.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Convert

set_option autoImplicit false
set_option maxRecDepth 2000
namespace FixedK80

lemma finite_laplace_lower {ι : Type*} [Fintype ι] (M : RateMixture ι) (a t : ℝ) :
    Real.exp (-a*t) ≤ laplace M a t := by
  have tangent (i : ι) :
      Real.exp (-a*t) * (1 + (-a*t*M.rate i + a*t)) ≤
        Real.exp (-a*t*M.rate i) := by
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (-a*t*M.rate i+a*t)) (le_of_lt (Real.exp_pos (-a*t)))
    have he : Real.exp (-a*t) * Real.exp (-a*t*M.rate i+a*t) =
        Real.exp (-a*t*M.rate i) := by rw [← Real.exp_add]; congr 1 <;> ring
    rw [he] at h
    convert h using 1 <;> ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (tangent i) (M.weight_nonneg i))
  have he : (∑ i, M.weight i * (Real.exp (-a*t) * (1+(-a*t*M.rate i+a*t)))) =
      Real.exp (-a*t) := by
    calc
      _ = (∑ i, (Real.exp (-a*t)*(1+a*t))*M.weight i) -
          ∑ i, (Real.exp (-a*t)*(a*t))*(M.weight i*M.rate i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, M.weight_sum, M.mean_one]; ring
  rw [he] at h
  exact h

lemma coordinates {m s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s) :
    0 < slow s ∧ slow s < 1 ∧ 0 < fast m s ∧ (fast m s)^2 ≤ slow s := by
  refine ⟨Real.exp_pos _, ?_, Real.exp_pos _, ?_⟩
  · unfold slow
    exact Real.exp_lt_one_iff.mpr (by linarith)
  · unfold slow fast
    have hms := mul_le_mul_of_nonneg_right hm (le_of_lt hs)
    calc
      Real.exp (-m*s)^2 = Real.exp ((-m*s)+(-m*s)) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by nlinarith)

lemma positive_denominators {b c : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hc2 : c^2 ≤ b) :
    0 < 1+b+2*c ∧ 0 < 1+b-2*c ∧ 0 < 1-b ∧ 0 < (1+b)^2-4*c^2 := by
  have hs : 0 < (1-b)^2 := sq_pos_of_pos (by linarith)
  have hd : 0 < (1+b)^2-4*c^2 := by nlinarith
  refine ⟨by positivity, ?_, by linarith, hd⟩
  by_contra h
  have he : 1+b ≤ 2*c := by linarith
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 1+b) he
  nlinarith

lemma coefficient_bound {m s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s) :
    2*(fast m s)^2*(m*(1-slow s)+slow s) ≤ slow s*(1+slow s) := by
  obtain ⟨hb, hb1, hc, hc2⟩ := coordinates hm hs
  have hr : 0 ≤ 2*m-1 := by linarith
  have hsb : 1-slow s ≤ s := by
    have h := Real.add_one_le_exp (-s)
    unfold slow
    linarith
  have he : 1+(2*m-1)*(1-slow s) ≤ Real.exp ((2*m-1)*s) := by
    have h := Real.add_one_le_exp ((2*m-1)*s)
    have h' := mul_le_mul_of_nonneg_left hsb hr
    linarith
  have hb0 : 0 ≤ slow s := le_of_lt hb
  have hx : 0 ≤ (2*m-1)*(1-slow s) := mul_nonneg hr (by linarith)
  have he1 : 1 ≤ Real.exp ((2*m-1)*s) := by linarith
  have hmul := mul_nonneg (sub_nonneg.mpr he1) hb0
  have he' : 1+slow s+(2*m-1)*(1-slow s) ≤
      Real.exp ((2*m-1)*s)*(1+slow s) := by nlinarith
  have hprod : (fast m s)^2 * Real.exp ((2*m-1)*s) = slow s := by
    unfold fast slow
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left he' (sq_nonneg (fast m s))
  rw [← mul_assoc, hprod] at h
  nlinarith

lemma score_decomposition {m b c B C : ℝ} (h0 : 1+b+2*c ≠ 0)
    (h1 : 1+b-2*c ≠ 0) (h2 : 1-b ≠ 0) (hd : (1+b)^2-4*c^2 ≠ 0) :
    score m b c B C = slowCoefficient m b c*(B-b) + fastCoefficient m b c*(C-c) := by
  have hfactor : (1+b)^2-4*c^2 = (1+b+2*c)*(1+b-2*c) := by ring
  unfold score slowCoefficient fastCoefficient
  simp only [hfactor]
  field_simp [h0, h1, h2]
  <;> ring

lemma coefficients_sign {m s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s) :
    slowCoefficient m (slow s) (fast m s) ≤ 0 ∧
    fastCoefficient m (slow s) (fast m s) < 0 := by
  obtain ⟨hb, hb1, hc, hc2⟩ := coordinates hm hs
  obtain ⟨h0,h1,h2,hd⟩ := positive_denominators hb hb1 hc hc2
  constructor
  · unfold slowCoefficient
    apply div_nonpos_of_nonpos_of_nonneg
    · have h := coefficient_bound hm hs
      linarith
    · exact le_of_lt (mul_pos h2 hd)
  · unfold fastCoefficient
    apply div_neg_of_neg_of_pos _ hd
    have hmb := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1+slow s)
    have h : slow s-m*(1+slow s) < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) h

lemma score_negative {m s B C : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : slow s ≤ B) (hC : fast m s < C) :
    score m (slow s) (fast m s) B C < 0 := by
  obtain ⟨hb, hb1, hc, hc2⟩ := coordinates hm hs
  obtain ⟨h0,h1,h2,hd⟩ := positive_denominators hb hb1 hc hc2
  rw [score_decomposition (ne_of_gt h0) (ne_of_gt h1) (ne_of_gt h2) (ne_of_gt hd)]
  obtain ⟨hA,hD⟩ := coefficients_sign hm hs
  have hA' := mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.mpr hB)
  have hD' := mul_neg_of_neg_of_pos hD (sub_pos.mpr hC)
  linarith

lemma likelihood_hasDerivAt {m s : ℝ} (B C : ℝ) (hm : 1/2 ≤ m) (hs : 0 < s) :
    HasDerivAt (logLikelihood m B C)
      (score m (slow s) (fast m s) B C) s := by
  obtain ⟨hb0,hb1,hc0,hc2⟩ := coordinates hm hs
  obtain ⟨hp0,hp1,hp2,_⟩ := positive_denominators hb0 hb1 hc0 hc2
  have hb : HasDerivAt slow (-slow s) s := by
    change HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s
    simpa using (hasDerivAt_id s).neg.exp
  have hc : HasDerivAt (fast m) (-m*fast m s) s := by
    change HasDerivAt (fun x : ℝ => Real.exp (-m*x)) (-m*Real.exp (-m*s)) s
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-m)).exp
  have h0 := (((hb.const_add 1).add (hc.const_mul 2)).div_const 4).log
    (ne_of_gt (div_pos hp0 (by norm_num)))
  have h1 := (((hb.const_add 1).sub (hc.const_mul 2)).div_const 4).log
    (ne_of_gt (div_pos hp1 (by norm_num)))
  have h2 := ((hb.const_sub 1).div_const 4).log
    (ne_of_gt (div_pos hp2 (by norm_num)))
  simp only [Pi.add_apply, Pi.sub_apply] at h0 h1
  convert ((h0.const_mul ((1+B+2*C)/4)).add
    (h1.const_mul ((1+B-2*C)/4))).add (h2.const_mul ((1-B)/2)) using 1
  · rfl
  · unfold score
    field_simp [ne_of_gt hp0, ne_of_gt hp1, ne_of_gt hp2]
    <;> ring

lemma score_positive {m s B C : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : B ≤ slow s) (hC : C < fast m s) :
    0 < score m (slow s) (fast m s) B C := by
  obtain ⟨hb, hb1, hc, hc2⟩ := coordinates hm hs
  obtain ⟨h0,h1,h2,hd⟩ := positive_denominators hb hb1 hc hc2
  rw [score_decomposition (ne_of_gt h0) (ne_of_gt h1) (ne_of_gt h2) (ne_of_gt hd)]
  obtain ⟨hA,hD⟩ := coefficients_sign hm hs
  have hA' := mul_nonneg_of_nonpos_of_nonpos hA (sub_nonpos.mpr hB)
  have hD' := mul_pos_of_neg_of_neg hD (sub_neg.mpr hC)
  linarith

/-- Every local maximum is bracketed by the two spectral distances. -/
theorem local_max_spectral_bracket {m u v s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hmax : IsLocalMax (logLikelihood m (slow u) (fast m v)) s) :
    min u v ≤ s ∧ s ≤ max u v := by
  have hz := hmax.hasDerivAt_eq_zero (likelihood_hasDerivAt (slow u) (fast m v) hm hs)
  constructor
  · by_contra h
    have hlu : s < u := lt_of_lt_of_le (lt_of_not_ge h) (min_le_left _ _)
    have hlv : s < v := lt_of_lt_of_le (lt_of_not_ge h) (min_le_right _ _)
    have hB : slow u ≤ slow s := Real.exp_le_exp.mpr (by linarith)
    have hmv := mul_lt_mul_of_pos_left hlv (by linarith : 0 < m)
    have hC : fast m v < fast m s := Real.exp_lt_exp.mpr (by nlinarith)
    have hn := score_positive hm hs hB hC
    linarith
  · by_contra h
    have hlu : u < s := lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge h)
    have hlv : v < s := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge h)
    have hB : slow s ≤ slow u := Real.exp_le_exp.mpr (by linarith)
    have hmv := mul_lt_mul_of_pos_left hlv (by linarith : 0 < m)
    have hC : fast m s < fast m v := Real.exp_lt_exp.mpr (by nlinarith)
    have hn := score_negative hm hs hB hC
    linarith

/-- A computable bracket from the two positive empirical spectral coordinates. -/
theorem local_max_log_bracket {m B C s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : 0 < B) (hC : 0 < C) (hmax : IsLocalMax (logLikelihood m B C) s) :
    min (-Real.log B) (-Real.log C/m) ≤ s ∧
    s ≤ max (-Real.log B) (-Real.log C/m) := by
  have hm0 : m ≠ 0 := by linarith
  have hslow : slow (-Real.log B) = B := by simp [slow, Real.exp_log hB]
  have hfast : fast m (-Real.log C/m) = C := by
    unfold fast
    have h : -m * (-Real.log C/m) = Real.log C := by field_simp <;> ring
    rw [h, Real.exp_log hC]
  have h := local_max_spectral_bracket (m := m) (u := -Real.log B)
    (v := -Real.log C/m) hm hs
  rw [hslow, hfast] at h
  exact h hmax

theorem global_max_log_bracket {m B C s : ℝ} (hm : 1/2 ≤ m) (hs : 0 < s)
    (hB : 0 < B) (hC : 0 < C)
    (hmax : ∀ x, 0 < x → logLikelihood m B C x ≤ logLikelihood m B C s) :
    min (-Real.log B) (-Real.log C/m) ≤ s ∧
    s ≤ max (-Real.log B) (-Real.log C/m) := by
  apply local_max_log_bracket hm hs hB hC
  filter_upwards [Ioi_mem_nhds hs] with x hx
  exact hmax x hx

theorem mixture_score_negative {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t) (hst : t < s) :
    score m (slow s) (fast m s) (laplace M 1 t) (laplace M m t) < 0 := by
  have hs := lt_trans ht hst
  apply score_negative hm hs
  · calc
      slow s ≤ Real.exp (-1*t) := by
        unfold slow
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ laplace M 1 t := finite_laplace_lower M 1 t
  · calc
      fast m s < Real.exp (-m*t) := by
        unfold fast
        apply Real.exp_lt_exp.mpr
        have hmt := mul_lt_mul_of_pos_left hst (by linarith : 0 < m)
        nlinarith
      _ ≤ laplace M m t := finite_laplace_lower M m t

/-- Every positive local population-likelihood maximum lies at or below the true distance. -/
theorem local_max_no_overestimate {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : IsLocalMax (mixtureLikelihood M m t) s) : s ≤ t := by
  by_contra h
  have hst := lt_of_not_ge h
  have hs := lt_trans ht hst
  have hd : HasDerivAt (mixtureLikelihood M m t)
      (score m (slow s) (fast m s) (laplace M 1 t) (laplace M m t)) s :=
    likelihood_hasDerivAt _ _ hm hs
  have hz := hmax.hasDerivAt_eq_zero hd
  have hn := mixture_score_negative M hm ht hst
  linarith

/-- No global maximum over positive distances can overestimate the true distance. -/
theorem global_max_no_overestimate {ι : Type*} [Fintype ι] (M : RateMixture ι)
    {m t s : ℝ} (hm : 1/2 ≤ m) (ht : 0 < t)
    (hmax : ∀ x, 0 < x → mixtureLikelihood M m t x ≤ mixtureLikelihood M m t s) : s ≤ t := by
  by_contra h
  have hst := lt_of_not_ge h
  have hs := lt_trans ht hst
  have hlocal : IsLocalMax (mixtureLikelihood M m t) s := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hmax x hx
  exact h (local_max_no_overestimate M hm ht hlocal)

end FixedK80
