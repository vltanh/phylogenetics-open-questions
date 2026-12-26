module
public import CPMoments.Extremes
@[expose] public noncomputable section

namespace CPMoments
open scoped BigOperators

private theorem prob_numerator_mul (M : Model) (n a j : ℕ) :
    (∑ t ∈ allTrees n, if t.rank = a then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) /
      total M n = prob M n a * (a : ℝ)^j := by
  unfold prob average
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.rank = a <;> simp [ht]

theorem raw_two_atoms (M : Model) (n j a b : ℕ) (hab : a ≠ b) :
    raw M n j =
      prob M n a * (a : ℝ)^j + prob M n b * (b : ℝ)^j +
        on M n (fun r => r ≠ a ∧ r ≠ b) id j / total M n := by
  classical
  have hsum : (∑ t ∈ allTrees n, (t.weight M : ℝ)*(t.rank : ℝ)^j) =
      (∑ t ∈ allTrees n, if t.rank = a then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) +
      (∑ t ∈ allTrees n, if t.rank = b then (t.weight M : ℝ)*(t.rank : ℝ)^j else 0) +
       on M n (fun r => r ≠ a ∧ r ≠ b) id j := by
    simp only [on, id, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ha : t.rank = a
    · have hb : t.rank ≠ b := fun h => hab (ha.symm.trans h)
      simp [ha, hab]
    · by_cases hb : t.rank = b <;> simp [ha, hb, hab.symm]
  unfold raw average
  rw [hsum, add_div, add_div, prob_numerator_mul, prob_numerator_mul]

theorem finiteRemainder_of_rank_cut (M : Model) (n j : ℕ)
    (horder : pseudoRank n < catRank n)
    (hcut : ∀ r ∈ support n, r ≤ thirdRank n ∨ r = pseudoRank n ∨ r = catRank n) :
    0 ≤ remainder M n j ∧ remainder M n j ≤ (thirdRank n : ℝ)^j := by
  classical
  let B := fun r => r ≠ catRank n ∧ r ≠ pseudoRank n
  have hR : remainder M n j = on M n B id j / total M n := by
    unfold remainder pcat ppseudo
    rw [raw_two_atoms M n j _ _ (Nat.ne_of_gt horder)]
    ring
  have hzero : 0 ≤ on M n B id j := by
    unfold on
    apply Finset.sum_nonneg
    intro t _
    split_ifs <;> positivity
  rw [hR]
  refine ⟨div_nonneg hzero (Nat.cast_nonneg _),?_⟩
  by_cases hN : total M n = 0
  · simp [hN]
  have hpos : (0 : ℝ) < total M n := by
    exact_mod_cast Nat.pos_of_ne_zero hN
  apply (div_le_iff₀ hpos).2
  unfold on
  simp only [total, Nat.cast_sum, Finset.mul_sum, id]
  apply Finset.sum_le_sum
  intro t ht
  by_cases hb : B t.rank
  · have hr : t.rank ≤ thirdRank n := by
      have hs : t.rank ∈ support n := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      rcases hcut t.rank hs with h | h | h
      · exact h
      · exact (hb.2 h).elim
      · exact (hb.1 h).elim
    rw [ite_eq_left hb, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) _) (Nat.cast_nonneg _)
  · rw [ite_eq_right hb]
    positivity

theorem variance_residual_identity (M : Model) (n : ℕ) :
    variance M n - pcat M n*(1-pcat M n)*(catRank n : ℝ)^2 =
      -2*pcat M n*ppseudo M n*catRank n*pseudoRank n +
      ppseudo M n*(1-ppseudo M n)*(pseudoRank n : ℝ)^2 + remainder M n 2 -
      2*(pcat M n*catRank n + ppseudo M n*pseudoRank n)*remainder M n 1 -
      (remainder M n 1)^2 := by
  unfold remainder variance
  ring

end CPMoments
