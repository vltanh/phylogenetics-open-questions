module

public import RateVariation.Defs
public import RateVariation.Secant

@[expose] public section

/-! The analytic core.  All sign and interval hypotheses are explicit;
monotonicity is proved, never included in a model assumption. -/

noncomputable section
namespace RateVariation
open Set

theorem exp_sub_one_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    0 < Real.exp (q * r) - 1 := by
  have h := Real.exp_lt_exp.mpr (mul_pos hq hr)
  simpa only [Real.exp_zero] using sub_pos.mpr h

theorem expRatio_hasDerivAt {q c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (expRatio q c)
      ((q * Real.exp (q * r) * (Real.exp (c * r) - 1) -
        (Real.exp (q * r) - 1) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  have hq := (((hasDerivAt_id r).const_mul q).exp).sub_const 1
  have hc' := (((hasDerivAt_id r).const_mul c).exp).sub_const 1
  unfold expRatio
  convert hq.div hc' (exp_sub_one_pos hc hr).ne' using 1 <;>
    first | (funext x; rfl) | (simp only [id_eq, mul_one]; ring)

theorem expRatio_derivative_neg {q c r : ℝ}
    (hq : 0 < q) (hqc : q < c) (hr : 0 < r) :
    deriv (expRatio q c) r < 0 := by
  have hc : 0 < c := lt_trans hq hqc
  have hθ : 0 < q / c := div_pos hq hc
  have hθ' : 0 < 1 - q / c := by
    have := (div_lt_one hc).2 hqc
    linarith
  have hconv : Real.exp (-(q * r)) <
      1 - q / c + (q / c) * Real.exp (-(c * r)) := by
    have h := strictConvexOn_exp.2
      (show (0 : ℝ) ∈ (univ : Set ℝ) from mem_univ _)
      (show -(c * r) ∈ (univ : Set ℝ) from mem_univ _)
      (show (0 : ℝ) ≠ -(c * r) by nlinarith [mul_pos hc hr])
      hθ' hθ (show (1 - q / c) + q / c = 1 by ring)
    have he : (1 - q / c) * 0 + (q / c) * (-(c * r)) = -(q * r) := by
      field_simp [hc.ne']
      <;> ring
    simpa only [smul_eq_mul, he, Real.exp_zero, mul_one] using h
  rw [Real.exp_neg, Real.exp_neg] at hconv
  have hgap : (Real.exp (q * r))⁻¹ -
      (1 - q / c + (q / c) * (Real.exp (c * r))⁻¹) < 0 :=
    sub_neg.mpr hconv
  have hn : q * Real.exp (q * r) * (Real.exp (c * r) - 1) -
      (Real.exp (q * r) - 1) * (c * Real.exp (c * r)) < 0 := by
    have hid : q * Real.exp (q * r) * (Real.exp (c * r) - 1) -
        (Real.exp (q * r) - 1) * (c * Real.exp (c * r)) =
        ((Real.exp (q * r))⁻¹ -
          (1 - q / c + (q / c) * (Real.exp (c * r))⁻¹)) *
            (c * Real.exp (q * r) * Real.exp (c * r)) := by
      field_simp [hc.ne', Real.exp_ne_zero]
      <;> ring
    rw [hid]
    exact mul_neg_of_neg_of_pos hgap
      (mul_pos (mul_pos hc (Real.exp_pos _)) (Real.exp_pos _))
  rw [(expRatio_hasDerivAt hc hr).deriv]
  exact div_neg_of_neg_of_pos hn (sq_pos_of_pos (exp_sub_one_pos hc hr))

theorem expRatio_strictAntiOn {q c : ℝ} (hq : 0 < q) (hqc : q < c) :
    StrictAntiOn (expRatio q c) (Ioi 0) := by
  have hc : 0 < c := lt_trans hq hqc
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro r hr
    exact (expRatio_hasDerivAt hc hr).continuousAt.continuousWithinAt
  · intro r hr
    have hr' : 0 < r := by simpa only [interior_Ioi, mem_Ioi] using hr
    exact expRatio_derivative_neg hq hqc hr'

theorem admissible_iff_ratio_sum {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    admissible a b c r ↔ 1 ≤ expRatio a c r + expRatio b c r := by
  unfold admissible expRatio
  rw [← add_div, le_div_iff₀ (exp_sub_one_pos hc hr)]
  constructor
  · rintro ⟨_, h⟩
    linarith
  · intro h
    exact ⟨hr, by linarith⟩

/-- The admissible inverse-shape domain is an initial interval. -/
theorem admissible_downward {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : 0 < r) (hrs : r ≤ s) (hs : admissible a b c s) :
    admissible a b c r := by
  by_cases hcb : c ≤ b
  · have hA : 1 < Real.exp (a * r) := by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (mul_pos ha hr)
    have hBC : Real.exp (c * r) ≤ Real.exp (b * r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcb hr.le)
    exact ⟨hr, by linarith⟩
  · have hbc : b < c := lt_of_not_ge hcb
    have hA := (expRatio_strictAntiOn ha (lt_trans hab hbc)).antitoneOn
      hr hs.1 hrs
    have hB := (expRatio_strictAntiOn (lt_trans ha hab) hbc).antitoneOn
      hr hs.1 hrs
    apply (admissible_iff_ratio_sum hc hr).2
    have hs' := (admissible_iff_ratio_sum hc hs.1).1 hs
    linarith

theorem shapeRatio_hasDerivAt {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (shapeRatio a b c)
      (((b * Real.exp (b * r) - a * Real.exp (a * r)) *
          (Real.exp (c * r) - 1) -
        (Real.exp (b * r) - Real.exp (a * r)) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  have ha := ((hasDerivAt_id r).const_mul a).exp
  have hb := ((hasDerivAt_id r).const_mul b).exp
  have hc' := (((hasDerivAt_id r).const_mul c).exp).sub_const 1
  unfold shapeRatio
  convert (hb.sub ha).div hc' (exp_sub_one_pos hc hr).ne' using 1 <;>
    first | (funext x; rfl) | (simp only [Pi.sub_apply, id_eq, mul_one]; ring)

theorem shapeRatio_derivative_pos {a b c r : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) :
    0 < deriv (shapeRatio a b c) r := by
  have hA : 1 < Real.exp (a * r) := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (mul_pos ha hr.1)
  have hAB : Real.exp (a * r) < Real.exp (b * r) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hab hr.1)
  have hC : 1 < Real.exp (c * r) := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (mul_pos hc hr.1)
  have hs := entropySecant_strict hA hAB hC
    (show Real.exp (c * r) ≤ Real.exp (a * r) + Real.exp (b * r) - 1 by
      linarith [hr.2])
  simp only [entropySecant, Real.log_exp, Real.log_one, mul_zero, sub_zero] at hs
  have hs' := (div_lt_div_iff₀ (sub_pos.mpr hC) (sub_pos.mpr hAB)).1 hs
  have hn : 0 <
      (b * Real.exp (b * r) - a * Real.exp (a * r)) * (Real.exp (c * r) - 1) -
        (Real.exp (b * r) - Real.exp (a * r)) * (c * Real.exp (c * r)) := by
    have hp : 0 < r *
        ((b * Real.exp (b * r) - a * Real.exp (a * r)) * (Real.exp (c * r) - 1) -
          (Real.exp (b * r) - Real.exp (a * r)) * (c * Real.exp (c * r))) := by
      nlinarith only [hs']
    exact (mul_pos_iff_of_pos_left hr.1).1 hp
  rw [(shapeRatio_hasDerivAt hc hr.1).deriv]
  exact div_pos hn (sq_pos_of_pos (exp_sub_one_pos hc hr.1))

/-- Strictness holds across any two admissible points, not merely locally. -/
theorem shapeRatio_strict {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) (hs : admissible a b c s)
    (hrs : r < s) : shapeRatio a b c r < shapeRatio a b c s := by
  have hm : StrictMonoOn (shapeRatio a b c) (Icc r s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc r s)
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hr.1 hx.1
      exact (shapeRatio_hasDerivAt hc hx0).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x ∈ Ioo r s := by simpa only [interior_Icc] using hx
      have hxa := admissible_downward ha hab hc (lt_trans hr.1 hx'.1) hx'.2.le hs
      exact shapeRatio_derivative_pos ha hab hc hxa
  exact hm ⟨le_rfl, hrs.le⟩ ⟨hrs.le, le_rfl⟩ hrs

theorem fitsShape_unique {ω D Δ a b c r s : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hr : fitsShape ω D Δ a b c r) (hs : fitsShape ω D Δ a b c s) : r = s := by
  have hD : D ≠ 0 := by
    intro h
    have he := hr.2
    rw [h, zero_mul] at he
    exact (mul_ne_zero (mul_ne_zero hω hΔ.ne') (exp_sub_one_pos hc hr.1.1).ne') he.symm
  have heq : shapeRatio a b c r = shapeRatio a b c s := by
    unfold shapeRatio
    apply (div_eq_div_iff (exp_sub_one_pos hc hr.1.1).ne'
      (exp_sub_one_pos hc hs.1.1).ne').2
    apply (mul_left_cancel₀ hD)
    calc
      D * ((Real.exp (b * r) - Real.exp (a * r)) * (Real.exp (c * s) - 1)) =
          (D * (Real.exp (b * r) - Real.exp (a * r))) * (Real.exp (c * s) - 1) := by ring
      _ = ((2 * ω - 1) * Δ * (Real.exp (c * r) - 1)) *
          (Real.exp (c * s) - 1) := by rw [hr.2]
      _ = ((2 * ω - 1) * Δ * (Real.exp (c * s) - 1)) *
          (Real.exp (c * r) - 1) := by ring
      _ = (D * (Real.exp (b * s) - Real.exp (a * s))) *
          (Real.exp (c * r) - 1) := by rw [hs.2]
      _ = D * ((Real.exp (b * s) - Real.exp (a * s)) *
          (Real.exp (c * r) - 1)) := by ring
  rcases lt_trichotomy r s with hrs | hrs | hrs
  · exact False.elim ((shapeRatio_strict ha hab hc hr.1 hs.1 hrs).ne heq)
  · exact hrs
  · exact False.elim ((shapeRatio_strict ha hab hc hs.1 hr.1 hrs).ne heq.symm)

end RateVariation
