module

public import SweepTracts.Bounds
public import SweepTracts.Threshold

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

open Filter Topology

/-- `thm:neutral` Integral of the regularized neutral bound. -/
theorem integrated_envelope (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    IntegrableOn (fun d => 13*q*Real.exp (-d)/(1-(1-q)*Real.exp (-d))) (Set.Ioi (0:ℝ)) ∧
    (∫ d in Set.Ioi (0:ℝ), 13*q*Real.exp (-d)/(1-(1-q)*Real.exp (-d))) =
    13*q*Real.log q⁻¹ / (1-q) := by
  let g (d : ℝ) := (13*q/(1-q)) * Real.log (1-(1-q)*Real.exp (-d))
  let f (d : ℝ) := 13*q*Real.exp (-d)/(1-(1-q)*Real.exp (-d))
  have hq₀ : 0 < 1-q := by linarith
  have hpos (d : ℝ) (hd : 0 ≤ d) : 0 < 1-(1-q)*Real.exp (-d) := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
    nlinarith
  have hg (d : ℝ) (hd : d ∈ Set.Ici (0:ℝ)) : HasDerivAt g (f d) d := by
    have h := ((((hasDerivAt_id' d).neg.exp.const_mul (1-q)).const_sub 1).log
      (hpos d hd).ne').const_mul (13*q/(1-q))
    convert h using 1
    unfold f
    field_simp
    simp [mul_comm]
  have hf (d : ℝ) (hd : d ∈ Set.Ioi (0:ℝ)) : 0 ≤ f d :=
    div_nonneg (by positivity) (hpos d (le_of_lt hd)).le
  have hl : Tendsto g atTop (𝓝 0) := by
    have h := (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1-q)).const_sub 1).log
      (by norm_num)).const_mul (13*q/(1-q))
    simpa [g] using h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hg hf hl, ?_⟩
  change (∫ d in Set.Ioi (0:ℝ), f d) = _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg hf hl]
  simp [g, Real.log_inv]
  ring

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- `thm:neutral` Conditional neutral width for the bounded covariance class. -/
theorem neutral_width (w : I → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (u : (I → A) → ℝ)
    (hp : mean (productLaw w) (score C) = p) (h₀ : 0 < p) (h₁ : p < 1)
    (hu : killed (jump w) C 0 (fun x => if C x then 1 else 0) u)
    (q : ℝ) (hq : 0 < q) (hq' : q < 1)
    (hc : ∀ d > 0, neutralCov (productLaw w) C p (future w (centered C p)) d *
      (1-Real.exp (-d)) ≤ 12*q*Real.exp (-d)) :
    2 * mean (conditioned (productLaw w) C p) u ≤
    26*q*Real.log q⁻¹ / ((1-q)*p*(1-p)^2) := by
  let c := neutralCov (productLaw w) C p (future w (centered C p))
  have hcen := centered_mean (productLaw w) C p (product_mass w hw₁) hp
  have henergy := integrated_covariance w hw hw₁ C p u hcen hu
  have hc₀ (d : ℝ) : 0 ≤ c d := by
    unfold c
    rw [covariance_series w hw₁]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hw i _) (sq_nonneg _))
  have hle (d : ℝ) (hd : 0 < d) : c d ≤ 1 := by
    have hanti := (neutral_strict w hw hw₁ C p hp h₀ h₁ hd).le
    change c d ≤ c 0 at hanti
    apply hanti.trans
    unfold c neutralCov
    simp only [reset_zero]
    refine le_trans ?_ (product_mass w hw₁).le
    apply Finset.sum_le_sum
    intro x _
    have hπ : 0 ≤ productLaw w x := Finset.prod_nonneg fun i _ => hw i _
    rw [mul_assoc]
    apply mul_le_of_le_one_right hπ
    unfold centered
    split <;> nlinarith
  have hints := integrated_envelope q hq hq'
  have hint : (∫ d in Set.Ioi (0:ℝ), c d) ≤ 13*q*Real.log q⁻¹ / (1-q) := by
    rw [← hints.2]
    apply integral_mono_of_nonneg (Eventually.of_forall hc₀) hints.1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    exact smooth_envelope q _ _ hq (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hd))) (hc d hd) (hle d hd)
  have hmean : mean (conditioned (productLaw w) C p) u = mean (productLaw w) u / p := by
    unfold mean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold conditioned score
    have hx := hu x
    cases h : C x
    · simp [h] at hx
      simp [hx]
    · simp
      ring
  rw [hmean, le_div_iff₀ (mul_pos (mul_pos (sub_pos.mpr hq') h₀) (pow_pos (sub_pos.mpr h₁) 2))]
  have hb := (le_div_iff₀ (sub_pos.mpr hq')).mp (henergy.trans hint)
  field_simp
  rw [one_div]
  nlinarith only [hb]

end SweepTracts
