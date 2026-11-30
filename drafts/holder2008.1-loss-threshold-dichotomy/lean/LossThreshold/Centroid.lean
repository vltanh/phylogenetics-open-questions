import LossThreshold.Consensus

namespace LossThreshold
open scoped BigOperators

variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]

/-- Expected gamma-TP plus TN is the same gain objective after positive scaling. -/
theorem centroid_decomposition (P : Posterior I B) (a gamma : ℚ)
    (hscale : (gamma+1)*a=1) (S : Finset B) :
    centroidScore P gamma S = centroidBaseline P + (gamma+1)*gain P a S := by
  have hp (b : B) :
      (if b ∈ S then gamma*marginal P b else 1-marginal P b) =
        (1-marginal P b)+(gamma+1)*(if b ∈ S then marginal P b-a else 0) := by
    by_cases hs : b ∈ S
    · simp only [hs,if_true]
      nlinarith [hscale]
    · simp [hs]
  unfold centroidScore
  simp_rw [hp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, centroidBaseline, gain]

theorem centroid_order (P : Posterior I B) (a gamma : ℚ)
    (hscale : (gamma+1)*a=1) (hgamma : 0 < gamma+1) (S T : Finset B) :
    centroidScore P gamma T ≤ centroidScore P gamma S ↔ risk P a S ≤ risk P a T := by
  rw [centroid_decomposition P a gamma hscale S,
    centroid_decomposition P a gamma hscale T,
    risk_decomposition, risk_decomposition]
  constructor
  · intro h
    have hm : (gamma+1)*gain P a T ≤ (gamma+1)*gain P a S := by linarith
    have hg := (mul_le_mul_iff_right₀ hgamma).mp hm
    linarith
  · intro h
    have hg : gain P a T ≤ gain P a S := by linarith
    have hm := (mul_le_mul_iff_right₀ hgamma).mpr hg
    linarith

theorem centroid_parameter (gamma : ℚ) (hgamma : 1 < gamma) :
    0 < 1/(gamma+1) ∧ 1/(gamma+1) < 1/2 ∧
      (gamma+1)*(1/(gamma+1))=1 := by
  have hp : 0 < gamma+1 := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · apply (div_lt_div_iff₀ hp (by norm_num : (0 : ℚ) < 2)).mpr
    linarith
  · field_simp [ne_of_gt hp]

end LossThreshold
