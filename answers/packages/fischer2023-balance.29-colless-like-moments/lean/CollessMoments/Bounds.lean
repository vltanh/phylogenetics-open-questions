module

public import CollessMoments.Clades
import all CollessMoments.Defs
import all CollessMoments.Branching
import all CollessMoments.Clades

public noncomputable section
namespace CollessMoments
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

private theorem mean_two (M : Model) (t : Toll) : mean M t 2 = t 1 1 := by
  rw [mean_recurrence M t 2 (by decide), row_two, Finset.sum_singleton, prob2]
  simp [splitValue, mean_at_leaf]

private theorem mean_three (M : Model) (t : Toll) (hs : Symmetric t) :
    mean M t 3 = t 1 1 + t 1 2 := by
  rw [mean_recurrence M t 3 (by decide), row_three]
  norm_num [splitValue, mean_at_leaf, mean_two, prob3, hs 2 1, Finset.sum_insert]
  <;> ring

private theorem variance_two (M : Model) (t : Toll) : variance M t 2 = 0 := by
  rw [variance_recurrence M t 2 (by decide)]
  simp [rootVariance, row_two, prob2, variance_at_leaf, splitValue, mean_at_leaf, mean_two]

private theorem variance_three (M : Model) (t : Toll) (hs : Symmetric t) :
    variance M t 3 = 0 := by
  rw [variance_recurrence M t 3 (by decide)]
  norm_num [rootVariance, row_three, prob3, variance_at_leaf, variance_two, splitValue,
    mean_at_leaf, mean_two, mean_three M t hs, hs 2 1, Finset.sum_insert]
  <;> ring

theorem small_variance (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ)
    (hn : 1 ≤ n ∧ n ≤ 3) : variance M t n = 0 := by
  rcases hn with ⟨_,_⟩
  interval_cases n
  · exact variance_at_leaf M t
  · exact variance_two M t
  · exact variance_three M t hs

private theorem mean_four (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0) :
    mean M t 4 = (1-prob M 4 2)*(t 1 2+t 1 3) := by
  rw [mean_recurrence M t 4 (by decide), row_four]
  norm_num [splitValue, mean_at_leaf, mean_two, mean_three M t hs, hz, hs 3 1, Finset.sum_insert]
  rw [(prob4 M).1, (prob4 M).2.1]
  ring

theorem four_root_variance (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0) :
    rootVariance M t 4 = prob M 4 2 * (1-prob M 4 2) * (t 1 2+t 1 3)^2 := by
  rw [rootVariance, row_four, mean_four M t hs hz]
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
    0 ≤ rootVariance M t k := by
  rw [rootVariance]
  apply Finset.sum_nonneg
  intro i _
  have hp : 0 ≤ prob M k i := by cases M <;> unfold prob <;> positivity
  exact mul_nonneg hp (sq_nonneg _)

theorem four_expected_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : expectedClades M n 4 * prob M 4 2 * (1-prob M 4 2) *
      (t 1 2 + t 1 3)^2 ≤ variance M t n := by
  rw [variance_expected_clades M t n (by omega)]
  have h : expectedClades M n 4 * rootVariance M t 4 ≤
      ∑ k ∈ Finset.Icc 2 n, expectedClades M n k * rootVariance M t k :=
    Finset.single_le_sum
      (fun i _ => mul_nonneg (expected_clades_nonneg M n i) (root_variance_nonneg M t i))
      (Finset.mem_Icc.mpr ⟨by decide,hn⟩)
  rw [four_root_variance M t hs hz] at h
  simpa only [mul_assoc] using h

theorem four_leaf_bound_of_count (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) (hcount : expectedClades M n 4 = clades M n 4) :
    clades M n 4 * prob M 4 2 * (1-prob M 4 2) * (t 1 2+t 1 3)^2 ≤ variance M t n := by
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
    (n : ℝ)*(t 1 2+t 1 3)^2/(if M = .yule then 45 else 80) ≤ variance M t n := by
  refine le_trans ?_ (four_expected_bound M t hs hz n hn)
  rw [(prob4 M).2.2]
  have hq : 0 ≤ (t 1 2+t 1 3)^2 := sq_nonneg _
  cases M <;> simp at hcount ⊢ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hcount) hq]

theorem zero_variance_iff (M : Model) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (D : ℝ → ℝ → ℝ) (hD : Dissimilarity D) (n : ℕ) (hn : 4 ≤ n) :
    variance M (splitToll f D) n = 0 ↔ f 0+f 2 = 0 := by
  have hs : Symmetric (splitToll f D) := fun _ _ => hD.1 _ _
  have hz : ∀ i, splitToll f D i i = 0 := fun _ => (hD.2.2 _ _).mpr rfl
  constructor
  · intro hv
    by_contra hd
    have hpos : 0 < f 0 + f 2 := lt_of_le_of_ne (add_nonneg (hf 0) (hf 2)) (Ne.symm hd)
    have hne : childSize f 1 ≠ childSize f 2 := by
      norm_num [childSize]
      linarith
    have h12 : 0 < splitToll f D 1 2 := by
      unfold splitToll
      exact lt_of_le_of_ne (hD.2.1 _ _) (Ne.symm (fun he => hne ((hD.2.2 _ _).mp he)))
    have h13 : 0 ≤ splitToll f D 1 3 := hD.2.1 _ _
    have hx : 0 < (splitToll f D 1 2 + splitToll f D 1 3)^2 := sq_pos_of_pos (by linarith)
    have hq : 0 < prob M 4 2 ∧ 0 < 1-prob M 4 2 := by
      rw [(prob4 M).2.2]
      cases M <;> norm_num
    have hl := four_expected_bound M (splitToll f D) hs hz n hn
    have hp := mul_pos (mul_pos (mul_pos (expected_four_pos M n hn) hq.1) hq.2) hx
    linarith
  · intro h
    have h0 : f 0 = 0 := by linarith [hf 0, hf 2]
    have h2 : f 2 = 0 := by linarith [hf 0, hf 2]
    have ht : ∀ i j, splitToll f D i j = 0 := by
      intro i j
      apply (hD.2.2 _ _).mpr
      simp [childSize,h0,h2]
    have htree (u : Tree) : u.index (splitToll f D) = 0 := by
      induction u with
      | leaf => rfl
      | fork l r hl hr => simp [Tree.index, hl, hr, ht]
    unfold variance
    have hm : mean M (splitToll f D) n = 0 := by
      rw [mean, average_congr M n (g := fun _ => 0) (fun u _ => htree u)]
      exact average_const M n (by omega) 0
    simp [htree, hm, average_const M n (show 0 < n by omega)]

end CollessMoments
