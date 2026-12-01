module

public import LikelihoodFaces.Components
public import LikelihoodFaces.Weights

@[expose] public section

namespace LikelihoodFaces
open scoped BigOperators
noncomputable section
variable {V E : Type*} {r : ℕ} [Fintype E] [DecidableEq E]

theorem coefficient_le (d : Data V E r) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (C : Finset E) : coefficient d a C ≤ a ^ minimumCount d := by
  classical
  unfold coefficient
  by_cases h : Valid d C
  · rw [if_pos h]
    exact pow_le_pow_of_le_one ha0 ha1 (minimumCount_le d h)
  · rw [if_neg h]
    exact pow_nonneg ha0 _

theorem coefficient_eq_iff (d : Data V E r) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (C : Finset E) : coefficient d a C = a ^ minimumCount d ↔
      Valid d C ∧ componentCount d C = minimumCount d := by
  classical
  by_cases hv : Valid d C
  · simp only [coefficient, hv, ite_true, true_and]
    constructor
    · intro h
      apply Nat.le_antisymm
      · exact (pow_le_pow_iff_right_of_lt_one₀ ha0 ha1).mp (le_of_eq h.symm)
      · exact minimumCount_le d hv
    · intro h
      rw [h]
  · simp only [coefficient, hv, ite_false, false_and, iff_false]
    exact ne_of_lt (pow_pos ha0 _)

theorem likelihood_endpoint (d : Data V E r) (a : ℝ) (C : Finset E) :
    likelihood d a (endpoint C) = coefficient d a C := by
  classical
  simp [likelihood, weight_endpoint]

theorem maximum_endpoint_attained (d : Data V E r) (a : ℝ) :
    ∃ C : Finset E, likelihood d a (endpoint C) = a ^ minimumCount d := by
  classical
  obtain ⟨C, hv, hc⟩ := minimumCount_attained d
  refine ⟨C, ?_⟩
  rw [likelihood_endpoint]
  simp [coefficient, hv, hc]

theorem maximum_attained (d : Data V E r) (a : ℝ) :
    ∃ q : E → ℝ, Admissible q ∧ likelihood d a q = a ^ minimumCount d := by
  classical
  obtain ⟨C, hC⟩ := maximum_endpoint_attained d a
  exact ⟨endpoint C, endpoint_admissible C, hC⟩

end
end LikelihoodFaces
