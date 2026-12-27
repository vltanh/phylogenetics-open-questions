module

public import NetworkPrecision.Rectangle

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal NNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {z y d : ℝ} {s : ℕ}

abbrev copies (μ : Measure Ω) (s : ℕ) := Measure.pi fun _ : Fin s => μ

lemma exponential_integrable (hm : Measurable f) {b : ℝ} (hb : ∀ w, |f w| ≤ b) (z : ℝ) :
    Integrable (fun w => exp (z * f w)) μ := by
  refine Integrable.of_mem_Icc 0 (exp (|z| * b)) (by fun_prop) (ae_of_all _ fun w =>
    ⟨(exp_pos _).le, exp_le_exp.mpr ((le_abs_self _).trans ?_)⟩)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb w) (abs_nonneg z)

lemma moment_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable f)
    {b : ℝ} (hb : ∀ w, |f w| ≤ b) (h : mgf f μ z ≤ exp y) (s : ℕ) (a : ℝ) :
    (copies μ s).real {w | a ≤ z * ∑ j, f (w j)} ≤ exp (s*y - a) := by
  let g := fun w : Fin s → Ω => ∑ j, f (w j)
  have hg : Measurable g := by unfold g; fun_prop
  have u (w : Fin s → Ω) : |g w| ≤ s * b := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s := univ) (fun j _ => hb (w j))
  have k := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le)
    (exponential_integrable (μ := copies μ s) hg u z) (exp a)
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  simp only [exp_le_exp] at k
  apply k.trans
  simp only [g, mul_sum, exp_sum]
  rw [copies, integral_fintype_prod_eq_prod (fun _ : Fin s => fun x => exp (z * f x)),
    prod_const, card_univ, Fintype.card_fin, exp_natCast_mul]
  exact pow_le_pow_left₀ mgf_nonneg h s

lemma chord (z : ℝ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    exp (z * a) ≤ a * (exp z - 1) + 1 := by
  have k := convexOn_exp.2 (Set.mem_univ z) (Set.mem_univ 0)
    ha.1 (sub_nonneg.mpr ha.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at k
  rw [mul_comm]
  linarith

lemma bounded_mgf (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    mgf f μ z ≤ exp ((∫ w, f w ∂μ) * (exp z - 1)) := by
  have hf := Integrable.of_mem_Icc _ _ hm.aemeasurable (ae_of_all μ hb)
  have ht := exponential_integrable (μ := μ) hm
    (fun w => (abs_of_nonneg (hb w).1).trans_le (hb w).2) z
  apply (integral_mono ht ((hf.mul_const (exp z - 1)).add (integrable_const 1))
    (fun w => chord z (hb w))).trans
  simp only [Pi.add_apply]
  rw [integral_add (hf.mul_const _) (integrable_const _), integral_mul_const, integral_const]
  simpa using add_one_le_exp ((∫ w, f w ∂μ) * (exp z - 1))

lemma centered_mgf (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (z : ℝ) :
    mgf (fun w => f w - ∫ x, f x ∂μ) μ z ≤ exp (z^2/8) := by
  have h := (hasSubgaussianMGF_of_mem_Icc hm.aemeasurable (ae_of_all μ hb)).mgf_le z
  apply h.trans
  apply exp_le_exp.mpr
  norm_num
  linarith

lemma two_tails (hm : Measurable f) (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < (s : ℝ)) (hz : 0 < z)
    (hu : mgf (fun w => f w - ∫ x, f x ∂μ) μ z ≤ exp y)
    (hl : mgf (fun w => f w - ∫ x, f x ∂μ) μ (-z) ≤ exp y) (d : ℝ) :
    (copies μ s).real {w | |(∑ j, f (w j)) / (s:ℝ) - ∫ x, f x ∂μ| > d} ≤
      2 * exp (s * (y - z*d)) := by
  let p := ∫ x, f x ∂μ
  let g := fun w => f w - p
  have me : Measurable g := hm.sub_const _
  have b (w) : |g w| ≤ 1 + |p| :=
    (abs_sub _ _).trans (add_le_add_left
      ((abs_of_nonneg (hb w).1).trans_le (hb w).2) _)
  have upper := moment_tail μ me b hu s (z*(d*s))
  have lower := moment_tail μ me b hl s (z*(d*s))
  rw [two_mul, show (s:ℝ) * (y-z*d) = s*y-z*(d*s) from by ring]
  apply le_trans _ (add_le_add upper lower)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro w h
  change z*(d*s) ≤ z*(∑ j, g (w j)) ∨ z*(d*s) ≤ -z*(∑ j, g (w j))
  have eg : (∑ j, g (w j)) = (∑ j, f (w j)) - s*p := by simp [g, sum_sub_distrib]
  rw [eg]
  change d < |(∑ j, f (w j)) / (s:ℝ) - p| at h
  rcases lt_abs.mp h with h|h
  · left
    apply mul_le_mul_of_nonneg_left _ hz.le
    have j := (lt_div_iff₀ hs).mp ((lt_sub_iff_add_lt).mp h)
    linarith
  · right
    rw [neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have j := (div_lt_iff₀ hs).mp ((sub_lt_iff_lt_add).mp (lt_neg.mp h))
    linarith

lemma additive_exp (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable f)
    (hb : ∀ w, f w ∈ Set.Icc (0:ℝ) 1) (hs : 0 < (s : ℝ)) (hd : 0 < d) :
    (copies μ s).real {w | |(∑ j, f (w j)) / (s:ℝ) - ∫ x, f x ∂μ| > d} ≤
      2 * exp (-((s:ℝ) * (2*d^2))) := by
  have lo := centered_mgf (μ := μ) hm hb (-(4*d))
  rw [neg_sq] at lo
  apply (two_tails hm hb hs (by positivity) (centered_mgf hm hb (4*d)) lo d).trans
  exact le_of_eq (by ring_nf)

end
end NetworkPrecision
