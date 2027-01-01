module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem continuous_form {d : ℕ} (V : Channel d) : Continuous (form V) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

private theorem continuous_bell {d : ℕ} (V : Channel d) : Continuous (bell V) :=
  ((continuous_form V⁻¹).neg.div_const 2).rexp

private theorem form_coercive {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ form V v := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_form V).continuousOn
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hu).trans_ne one_ne_zero)
  have hpos : 0 < form V u := by simpa [form] using hV.dotProduct_mulVec_pos hu'
  refine ⟨form V u, hpos, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv, form]
  have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Vec d) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hv)
  have hscale : form V (‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * form V v := by
    rw [← inv_pow]
    simp only [form, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      sq, mul_assoc]
  have h : form V u ≤ form V (‖v‖⁻¹ • v) := hmin hunit
  rw [hscale, le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv))] at h
  rwa [mul_comm]

private theorem bell_bound {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, bell V z ≤ ∏ i, Real.exp (-a * (z i)^2) := by
  obtain ⟨c, hc, hbound⟩ := form_coercive hd hV.inv
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨c / 2 / d, by positivity, ?_⟩
  intro z
  have hsum : (∑ i, (z i)^2) ≤ (d : ℝ) * ‖z‖^2 := by
    calc
      _ ≤ ∑ _ : Fin d, ‖z‖^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = _ := by simp
  rw [bell, ← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum, neg_mul, neg_div, neg_le_neg_iff]
  calc
    _ ≤ c / 2 / d * ((d : ℝ) * ‖z‖^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = c * ‖z‖^2 / 2 := by rw [← mul_assoc, div_mul_cancel₀ _ hd'.ne', div_mul_eq_mul_div]
    _ ≤ _ := div_le_div_of_nonneg_right (hbound z) zero_le_two

theorem bell_integral {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) :
    Integrable (bell V) ∧ 0 < ∫ z, bell V z := by
  obtain ⟨a, ha, hbound⟩ := bell_bound hd hV
  have hg : Integrable (fun z : Vec d => ∏ i, Real.exp (-a * (z i)^2)) :=
    Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ x => Real.exp (-a * x^2)) fun _ => integrable_exp_neg_mul_sq ha
  have hn : 0 ≤ bell V := fun _ => (Real.exp_pos _).le
  have hi := hg.mono_nonneg (continuous_bell V).aestronglyMeasurable
    (.of_forall hn) (.of_forall hbound)
  exact ⟨hi, integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (continuous_bell V) hi hn (Real.exp_pos _).ne'⟩

theorem density_law {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef) (x : Vec d) :
    (∀ z, 0 ≤ density V (z - x)) ∧ Continuous (density V) ∧
    Integrable (fun z => density V (z - x)) ∧ (∫ z, density V (z - x)) = 1 := by
  obtain ⟨hi, hp⟩ := bell_integral hd hV
  refine ⟨fun _ => (div_pos (Real.exp_pos _) hp).le, (continuous_bell V).div_const _,
    (hi.comp_sub_right x).div_const _, ?_⟩
  rw [integral_sub_right_eq_self (density V) x]
  unfold density
  rw [integral_div, div_self hp.ne']

end CriticalCensus
