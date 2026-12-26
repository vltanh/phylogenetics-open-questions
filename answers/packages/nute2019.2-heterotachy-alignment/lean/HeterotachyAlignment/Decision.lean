module
public import HeterotachyAlignment.Defs

@[expose] public noncomputable section
namespace HeterotachyAlignment

theorem decision_threshold (α p v w₁ w₄ : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hp : 0 < p) (hv : 0 < v) (hw : 0 ≤ w₁) (hc : 0 < w₄) :
    4 * w₁ * (1 - fullPosterior α p v) < w₄ * fullPosterior α p v ↔
      4 * w₁ * v / (4 * w₁ * v + w₄ * p) < α := by
  have hu : 0 < 1 - α := sub_pos.mpr ha'
  have h : 0 < α * p + (1 - α) * v := by positivity
  have h' : 0 < 4 * w₁ * v + w₄ * p := by positivity
  unfold fullPosterior
  rw [div_lt_iff₀ h']
  field_simp
  constructor <;> intro <;> linarith

theorem pair_weight_prefers_full (α p v : ℝ) (ha : 0 < α) (ha' : α < 1)
    (hp : 0 < p) (hv : 0 < v) :
    4 * 0 * (1 - fullPosterior α p v) < 6 * fullPosterior α p v := by
  rw [decision_threshold α p v 0 6 ha ha' hp hv (le_refl _) (by norm_num)]
  simpa using ha

end HeterotachyAlignment
