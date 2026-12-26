module

public import CharacterEvidence.Defs

public section

open scoped BigOperators

namespace CharacterEvidence

private theorem matching_form (r s : ℝ) :
    quartetPattern r s compatiblePattern = matching r s := by
  norm_num [quartetPattern, matching, compatiblePattern, edgeTransition, Fintype.univ_bool]
  ring

private theorem mismatching_form (r s : ℝ) :
    quartetPattern r s incompatiblePattern = mismatching r := by
  norm_num [quartetPattern, mismatching, incompatiblePattern, edgeTransition, Fintype.univ_bool]
  ring

theorem quartet_formula (r s : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (_hs : 0 < s) (hs₁ : s < 1) :
    quartetPattern r s compatiblePattern = matching r s ∧
    quartetPattern r s incompatiblePattern = mismatching r ∧
    matching r s / mismatching r = 1 + 4 * r^2 * (1 - s) / (1 - r^2)^2 ∧
    1 < matching r s / mismatching r := by
  have hr2 : 0 < 1-r^2 := by nlinarith
  have hratio : matching r s / mismatching r = 1 + 4 * r^2 * (1 - s) / (1 - r^2)^2 := by
    unfold matching mismatching
    field_simp
    ring
  refine ⟨matching_form r s, mismatching_form r s, hratio, ?_⟩
  rw [hratio]
  exact lt_add_of_pos_right 1 (by positivity)

private theorem homogeneous_form (r : ℝ) (h : r ∈ Set.Ioo (0 : ℝ) 1) :
    matching r r / mismatching r = 1 + (4 * (r / (1+r))^2) * (1 / (1-r)) := by
  rw [(quartet_formula r r h.1 h.2 h.1 h.2).2.2.1]
  have h₁ : 0 < 1-r := sub_pos.mpr h.2
  have h₂ : 0 < 1+r := by linarith [h.1]
  have h₃ : 0 < 1-r^2 := by nlinarith [h.1,h.2]
  field_simp
  ring

theorem homogeneous_monotone :
    StrictMonoOn (fun r : ℝ => matching r r / mismatching r) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  change matching x x / mismatching x < matching y y / mismatching y
  rw [homogeneous_form x hx, homogeneous_form y hy]
  have hx₀ := hx.1
  have hy₀ := hy.1
  have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
  have hy₁ : 0 < 1-y := sub_pos.mpr hy.2
  have hinc : x / (1+x) < y / (1+y) :=
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hsq : (x / (1+x))^2 < (y / (1+y))^2 :=
    pow_lt_pow_left₀ hinc (by positivity) (by decide)
  have hinv : 1 / (1-x) ≤ 1 / (1-y) := by
    exact (div_le_div_iff₀ hx₁ hy₁).mpr (by linarith)
  apply add_lt_add_right
  calc
    _ < (4 * (y / (1+y))^2) * (1 / (1-x)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)

theorem copy_correlation (p c : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (_hc₀ : 0 ≤ c) (_hc₁ : c ≤ 1) :
    (twoPositions p c - p^2) / (p * (1 - p)) = c := by
  have hvar : 0 < p * (1-p) := mul_pos hp (sub_pos.mpr hp₁)
  apply (div_eq_iff hvar.ne').mpr
  unfold twoPositions
  ring

end CharacterEvidence
