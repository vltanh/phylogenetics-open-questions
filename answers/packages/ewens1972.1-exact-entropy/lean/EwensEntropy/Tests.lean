module
public import EwensEntropy.Distribution
import Mathlib.Tactic
public section
namespace EwensEntropy

/-- One-sided exact tests control their stated level, including atoms at the cutoff. -/
theorem tail_valid (k n : ℕ) (hk : 0<k) (hkn : k≤n) (score : List ℕ → ℝ)
    (level : ℚ) (hlevel : 0≤level) :
    probability k n (fun xs => probability k n (fun ys => score ys ≤ score xs) ≤ level) ≤ level := by
  classical
  let P := fun xs => probability k n (fun ys => score ys ≤ score xs) ≤ level
  let reject := (counts k n).filter P
  have eq : probability k n P = (∑ xs ∈ reject, weight xs)/total k n := by
    unfold probability reject
    rw [Finset.filter_congr_decidable (counts k n) P]
  change probability k n P ≤ level
  rw [eq]
  by_cases h : reject.Nonempty
  · obtain ⟨top,ht,limit⟩ := Finset.exists_max_image reject score h
    have bound := (Finset.mem_filter.mp ht).2
    apply le_trans _ bound
    apply div_le_div_of_nonneg_right _ (total_pos hk hkn).le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro xs hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,limit xs hx⟩
    · intro xs hx _
      exact (weight_pos (mem_counts.mp (Finset.mem_filter.mp hx).1).2.2).le
  · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using hlevel

private theorem collision_counts_a : [2,2,2,2,2,6] ∈ counts 6 16 := by
  rw [mem_counts]
  norm_num
private theorem collision_counts_b : [1,1,3,3,4,4] ∈ counts 6 16 := by
  rw [mem_counts]
  norm_num

/-- Distinct unordered configurations can have exactly the same information. -/
theorem collision :
    key [2,2,2,2,2,6] = 47775744 ∧ key [1,1,3,3,4,4] = 47775744 ∧
    entropy 16 [2,2,2,2,2,6] = entropy 16 [1,1,3,3,4,4] := by
  have a : key [2,2,2,2,2,6] = 47775744 := by norm_num [key]
  have b : key [1,1,3,3,4,4] = 47775744 := by norm_num [key]
  have f := @entropy_key 6 16 [2,2,2,2,2,6] (by decide) collision_counts_a
  have g := @entropy_key 6 16 [1,1,3,3,4,4] (by decide) collision_counts_b
  exact ⟨a,b,by rw [f,g,a,b]⟩

end EwensEntropy
