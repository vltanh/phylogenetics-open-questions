module

/- Adapted from the companion symmetric split toll formalization, PR #616
   (Apache-2.0), preserving the original finite probability model. -/

public import StairsTwo.Clades
import all StairsTwo.Defs
import all StairsTwo.Branching
import all StairsTwo.Clades

public noncomputable section
namespace StairsTwo
open scoped BigOperators

private theorem cath_small : cath 0 = 1 ∧ cath 1 = 1 ∧ cath 2 = 2 ∧ cath 3 = 5 := by
  decide

private theorem row_two : Finset.Ico 1 2 = {1} := by decide
private theorem row_three : Finset.Ico 1 3 = {1,2} := by decide
private theorem row_four : Finset.Ico 1 4 = {1,2,3} := by decide

private theorem prob2 (M : Model) : prob M 2 1 = 1 := by
  cases M <;> norm_num [prob, cath_small.1, cath_small.2.1]

private theorem prob3 (M : Model) : prob M 3 1 = 1/2 ∧ prob M 3 2 = 1/2 := by
  cases M <;> norm_num [prob, cath_small.1, cath_small.2.1, cath_small.2.2.1]

theorem prob4 (M : Model) :
    prob M 4 1 = (1-prob M 4 2)/2 ∧ prob M 4 3 = (1-prob M 4 2)/2 ∧
    prob M 4 2 = (if M = .yule then 1/3 else 1/5) := by
  cases M <;> norm_num [prob, cath_small.1, cath_small.2.1, cath_small.2.2.1, cath_small.2.2.2]

private theorem mean_two (M : Model) (t : Toll) : additiveMean M t 2 = t 1 1 := by
  rw [mean_recurrence M t 2 (by decide), row_two, Finset.sum_singleton, prob2]
  simp [splitValue, mean_at_leaf]

private theorem mean_three (M : Model) (t : Toll) (hs : Symmetric t) :
    additiveMean M t 3 = t 1 1 + t 1 2 := by
  rw [mean_recurrence M t 3 (by decide), row_three]
  norm_num [splitValue, mean_at_leaf, mean_two, prob3, hs 2 1, Finset.sum_insert]
  <;> ring

private theorem variance_two (M : Model) (t : Toll) : additiveVariance M t 2 = 0 := by
  rw [variance_recurrence M t 2 (by decide)]
  simp [additiveRootVariance, row_two, prob2, variance_at_leaf, splitValue, mean_at_leaf, mean_two]

private theorem variance_three (M : Model) (t : Toll) (hs : Symmetric t) :
    additiveVariance M t 3 = 0 := by
  rw [variance_recurrence M t 3 (by decide)]
  norm_num [additiveRootVariance, row_three, prob3, variance_at_leaf, variance_two, splitValue,
    mean_at_leaf, mean_two, mean_three M t hs, hs 2 1, Finset.sum_insert]
  <;> ring

theorem small_variance (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ)
    (hn : 1 ≤ n ∧ n ≤ 3) : additiveVariance M t n = 0 := by
  rcases hn with ⟨_,_⟩
  interval_cases n
  · exact variance_at_leaf M t
  · exact variance_two M t
  · exact variance_three M t hs

private theorem mean_four (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0) :
    additiveMean M t 4 = (1-prob M 4 2)*(t 1 2+t 1 3) := by
  rw [mean_recurrence M t 4 (by decide), row_four]
  norm_num [splitValue, mean_at_leaf, mean_two, mean_three M t hs, hz, hs 3 1, Finset.sum_insert]
  rw [(prob4 M).1, (prob4 M).2.1]
  ring

theorem four_root_variance (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0) :
    additiveRootVariance M t 4 = prob M 4 2 * (1-prob M 4 2) * (t 1 2+t 1 3)^2 := by
  rw [additiveRootVariance, row_four, mean_four M t hs hz]
  norm_num [splitValue, mean_at_leaf, mean_two, mean_three M t hs, hz, hs 3 1, Finset.sum_insert]
  rw [(prob4 M).1, (prob4 M).2.1]
  ring

theorem accumulated_nonneg (h : ℕ → ℝ) (hh : ∀ i, 0 ≤ h i) (p : Tree) : 0 ≤ accumulated h p := by
  induction p with
  | leaf => simp [accumulated]
  | fork l r hl hr => exact add_nonneg (add_nonneg hl hr) (hh _)

theorem expected_clades_nonneg (M : Model) (n k : ℕ) : 0 ≤ expectedClades M n k := by
  rw [expectedClades, average_as_mass]
  apply Finset.sum_nonneg
  intro u _
  exact mul_nonneg (by unfold mass; positivity) (accumulated_nonneg _ (by intro i; split <;> norm_num) u)

theorem root_variance_nonneg (M : Model) (t : Toll) (k : ℕ) :
    0 ≤ additiveRootVariance M t k := by
  rw [additiveRootVariance]
  apply Finset.sum_nonneg
  intro i _
  have hp : 0 ≤ prob M k i := by cases M <;> unfold prob <;> positivity
  exact mul_nonneg hp (sq_nonneg _)

theorem four_expected_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : expectedClades M n 4 * prob M 4 2 * (1-prob M 4 2) *
      (t 1 2 + t 1 3)^2 ≤ additiveVariance M t n := by
  rw [variance_expected_clades M t n (by omega)]
  have h : expectedClades M n 4 * additiveRootVariance M t 4 ≤
      ∑ k ∈ Finset.Icc 2 n, expectedClades M n k * additiveRootVariance M t k :=
    Finset.single_le_sum
      (fun i _ => mul_nonneg (expected_clades_nonneg M n i) (root_variance_nonneg M t i))
      (Finset.mem_Icc.mpr ⟨by decide,hn⟩)
  rw [four_root_variance M t hs hz] at h
  simpa only [mul_assoc] using h

theorem four_leaf_bound_of_count (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) (hcount : expectedClades M n 4 = clades M n 4) :
    clades M n 4 * prob M 4 2 * (1-prob M 4 2) * (t 1 2+t 1 3)^2 ≤ additiveVariance M t n := by
  rw [← hcount]
  exact four_expected_bound M t hs hz n hn

private theorem planted_four (k : ℕ) :
    ∃ u : Tree, u.size = k + 4 ∧ 1 ≤ accumulated (fun s => if s=4 then 1 else 0) u := by
  induction k with
  | zero =>
    refine ⟨caterpillar 3, by rw [caterpillar_size], ?_⟩
    norm_num [caterpillar, accumulated, Tree.size]
  | succ k ih =>
    obtain ⟨u,hu,hc⟩ := ih
    refine ⟨.fork .leaf u, ?_, ?_⟩
    · simp only [Tree.size, hu]; omega
    · rw [accumulated]
      have he : 0 ≤ (if Tree.leaf.size+u.size=4 then (1 : ℝ) else 0) := by split <;> norm_num
      simp only [accumulated, zero_add]
      linarith

theorem expected_four_pos (M : Model) (n : ℕ) (hn : 4 ≤ n) : 0 < expectedClades M n 4 := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  obtain ⟨u,hu,hc⟩ := planted_four k
  have hm := u.mem_allTrees
  rw [hu] at hm
  rw [expectedClades, average_as_mass]
  apply lt_of_lt_of_le _ (Finset.single_le_sum
    (fun x _ => mul_nonneg (by unfold mass; positivity)
      (accumulated_nonneg _ (by intro i; split <;> norm_num) x)) hm)
  apply mul_pos _ (by linarith)
  unfold mass
  exact div_pos (by exact_mod_cast u.weight_pos M)
    (by exact_mod_cast total_pos M (show 0 < k+4 by omega))

theorem linear_bound_of_clade_count (M : Model) (t : Toll) (hs : Symmetric t)
    (hz : ∀ i, t i i = 0) (n : ℕ) (hn : 4 ≤ n)
    (hcount : (if M = .yule then (n : ℝ)/10 else 5*(n : ℝ)/64) ≤ expectedClades M n 4) :
    (n : ℝ)*(t 1 2+t 1 3)^2/(if M = .yule then 45 else 80) ≤ additiveVariance M t n := by
  refine le_trans ?_ (four_expected_bound M t hs hz n hn)
  rw [(prob4 M).2.2]
  have hq : 0 ≤ (t 1 2+t 1 3)^2 := sq_nonneg _
  cases M <;> simp at hcount ⊢ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hcount) hq]

end StairsTwo
