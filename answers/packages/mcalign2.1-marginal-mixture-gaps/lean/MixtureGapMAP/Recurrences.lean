import MixtureGapMAP.Defs

open Finset
open scoped BigOperators

namespace MixtureGapMAP

theorem head_hazards (b : ℕ → ℝ) (k : ℕ) (positive : 0 < reachableHead b k) :
    reachableHead b k * (b k / reachableHead b k) = b k ∧
    reachableHead b k * (1 - b k / reachableHead b k) = reachableHead b (k+1) := by
  have consumed : reachableHead b k * (b k / reachableHead b k) = b k := by
    rw [← mul_div_assoc, mul_comm (reachableHead b k), mul_div_cancel_right₀ _ positive.ne']
  refine ⟨consumed, ?_⟩
  rw [mul_sub, mul_one, consumed]
  unfold reachableHead
  rw [sum_range_succ]
  ring

theorem completed_survival_difference {K : Type*} [Fintype K]
    (a r : K → ℝ) (n : ℕ) :
    completed a r n = tail a r n - tail a r (n+1) := by
  unfold completed tail
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

theorem marginalize_independent_blocks {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (localWeight : I → K → ℝ) :
    (∑ labels : I → K, ∏ i, localWeight i (labels i)) =
      ∏ i, (∑ k, localWeight i k) := by
  classical
  exact (Fintype.prod_sum localWeight).symm

theorem update_component (c r : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    convolution c r b (m+1) = r * convolution c r b m + c * b (m+1) := by
  unfold convolution
  rw [sum_range_succ, mul_sum]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  have exponent : m + 1 - u = (m - u) + 1 := by
    have present := mem_range.mp hu
    omega
  rw [exponent,pow_succ]
  ring

theorem observed_weights_from_moments {K J : Type*} [Fintype K] [Fintype J]
    (a r : K → ℝ) (b v : J → ℝ) (last n : ℕ)
    (h : ∀ i ≤ last, tail a r i = tail b v i)
    (hn : n < last) :
    tail a r n = tail b v n ∧ completed a r n = completed b v n := by
  refine ⟨h n hn.le, ?_⟩
  rw [completed_survival_difference, completed_survival_difference, h n hn.le, h (n+1) hn]

end MixtureGapMAP
