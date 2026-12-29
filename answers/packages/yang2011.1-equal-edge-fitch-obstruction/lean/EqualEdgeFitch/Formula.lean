import EqualEdgeFitch.History

set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000
set_option Elab.async false

namespace EqualEdgeFitch

lemma channel_normalized (r x : ℝ) (hr : r ≠ 0) :
    conservation r x + (r-1) * substitution r x = 1 := by
  unfold conservation substitution
  field_simp [hr]
  <;> ring

theorem physical_channel (r x : ℝ) (hr : 2 ≤ r) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ substitution r x ∧ 0 ≤ conservation r x ∧
    conservation r x ≤ 1 ∧ conservation r x + (r-1)*substitution r x = 1 := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hp : 0 ≤ substitution r x := div_nonneg (by linarith) (le_of_lt hr0)
  have hq : 0 ≤ conservation r x := by unfold conservation; positivity
  have hq1 : conservation r x ≤ 1 := by
    unfold conservation
    apply (div_le_one hr0).2
    have hprod := mul_nonneg hr1 (sub_nonneg.mpr hx1)
    nlinarith
  exact ⟨hp, hq, hq1, channel_normalized r x (ne_of_gt hr0)⟩

theorem physical_mass (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    mass r (conservation r x) (substitution r x) = 1 := by
  apply normalized_mass r hr
  apply channel_normalized
  exact_mod_cast (by omega : r ≠ 0)

theorem single_leaf_formula (r x : ℝ) (hr : r ≠ 0) :
    singleLeaf r x = (1 + (r-1)*x^2)/r := by
  unfold singleLeaf conservation substitution
  field_simp [hr]
  <;> ring

/-- The finite literal-history certificate, followed by polynomial simplification. -/
theorem accuracy_formula (r : ℕ) (hr : 2 ≤ r) (x : ℝ) :
    accuracy r x - singleLeaf r x =
      ((r : ℝ)-1)*x^2*(1-x)*cubic r x / (3*(r : ℝ)^3) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  unfold accuracy
  rw [accuracy_grouped]
  simp_rw [score_histogram_exact, multiplicity_polynomial r hr]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, scoreTable, scoreRows,
    falling, conservation, substitution, singleLeaf, cubic]
  field_simp [hr0]
  <;> ring

theorem sign_criterion (r : ℕ) (hr : 2 ≤ r) (x : ℝ)
    (hx : 0 < x) (hx1 : x < 1) :
    accuracy r x < singleLeaf r x ↔ cubic r x < 0 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : 0 < (r : ℝ) := by linarith
  have hr1 : 0 < (r : ℝ)-1 := by linarith
  have hxx : 0 < 1-x := by linarith
  have hc : 0 < (((r : ℝ)-1)*x^2*(1-x)) / (3*(r : ℝ)^3) := by positivity
  have he := accuracy_formula r hr x
  have hm : accuracy r x - singleLeaf r x =
      ((((r : ℝ)-1)*x^2*(1-x)) / (3*(r : ℝ)^3)) * cubic r x := by
    rw [he]
    ring
  rw [← sub_neg, hm]
  simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hc :
      ((((r : ℝ)-1)*x^2*(1-x))/(3*(r : ℝ)^3))*cubic r x <
      ((((r : ℝ)-1)*x^2*(1-x))/(3*(r : ℝ)^3))*0 ↔ cubic r x < 0)

/-- A fixed interior, positive-length witness for every sufficiently large alphabet. -/
theorem fixed_signal_formula (r : ℕ) (hr : 2 ≤ r) :
    singleLeaf r (1/12) - accuracy r (1/12) = deficit r := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have he := accuracy_formula r hr (1/12)
  have hi : ((r : ℝ)-1)*(1/12 : ℝ)^2*(1-(1/12 : ℝ))*cubic r (1/12) /
      (3*(r : ℝ)^3) = -deficit r := by
    unfold cubic deficit
    field_simp [hr0]
    <;> ring
  rw [hi] at he
  linarith

theorem witness_123 :
    singleLeaf 123 (1/12) = 133/8856 ∧
    accuracy 123 (1/12) = 62585921305/4167389316096 ∧
    singleLeaf 123 (1/12) - accuracy 123 (1/12) = 210023/4167389316096 := by
  have hf := fixed_signal_formula 123 (by norm_num)
  have hl : singleLeaf 123 (1/12) = 133/8856 := by
    norm_num [singleLeaf, conservation, substitution]
  norm_num [deficit] at hf
  constructor
  · exact hl
  constructor <;> linarith

end EqualEdgeFitch
