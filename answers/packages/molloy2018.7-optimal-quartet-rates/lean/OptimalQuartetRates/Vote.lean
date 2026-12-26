module

public import OptimalQuartetRates.VoteDefs

@[expose] public noncomputable section

namespace OptimalQuartetRates

open Finset

theorem win_bounds (a b c : ℕ) : 0 ≤ win a b c ∧ win a b c ≤ 1 := by
  unfold win
  split_ifs <;> norm_num

theorem win_dominates (a b c : ℕ) :
    win a (b+1) c ≤ win (a+1) b c ∧ win a b (c+1) ≤ win (a+1) b c := by
  by_cases h : b ≤ a ∧ c ≤ a
  · have full : win (a+1) b c = 1 := by
      unfold win
      simp [show ¬ a+1 < b by omega, show ¬ a+1 < c by omega,
        show b ≠ a+1 by omega, show c ≠ a+1 by omega]
    rw [full]
    exact ⟨(win_bounds _ _ _).2, (win_bounds _ _ _).2⟩
  · have left : win a (b+1) c = 0 := ite_eq_left (by omega)
    have right : win a b (c+1) = 0 := ite_eq_left (by omega)
    rw [left, right]
    exact ⟨(win_bounds _ _ _).1, (win_bounds _ _ _).1⟩

theorem win_pivotal (n : ℕ) :
    win n (n+1) 0 < win (n+1) n 0 ∧
    win n ((n+1)+1) 0 < win (n+1) (n+1) 0 := by
  unfold win
  simp

theorem vote_monotone (p p' : ℝ) (lt : p < p') (a b c : ℕ) :
    voteChance p a b c ≤ voteChance p' a b c ∧
    (win a (b+1) c < win (a+1) b c → voteChance p a b c < voteChance p' a b c) := by
  obtain ⟨l, r⟩ := win_dominates a b c
  have diff : voteChance p' a b c - voteChance p a b c =
      (p' - p) * ((win (a+1) b c - win a (b+1) c) +
        (win (a+1) b c - win a b (c+1))) / 2 := by
    unfold voteChance
    ring
  constructor
  · apply sub_nonneg.mp
    rw [diff]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr lt.le)
      (add_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r))) (by norm_num)
  · intro h
    apply sub_pos.mp
    rw [diff]
    exact div_pos (mul_pos (sub_pos.mpr lt)
      (add_pos_of_pos_of_nonneg (sub_pos.mpr h) (sub_nonneg.mpr r))) (by norm_num)

theorem vote_improves {ι : Type*} (xs : Finset ι) (w : ι → ℝ) (a b c : ι → ℕ)
    (nonneg : ∀ i ∈ xs, 0 ≤ w i)
    (pivotal : ∃ i ∈ xs, 0 < w i ∧ c i = 0 ∧ (b i = a i ∨ b i = a i + 1))
    (p p' : ℝ) (lt : p < p') :
    (∑ i ∈ xs, w i * voteChance p (a i) (b i) (c i)) <
      ∑ i ∈ xs, w i * voteChance p' (a i) (b i) (c i) := by
  apply sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (vote_monotone p p' lt _ _ _).1 (nonneg i hi)
  · obtain ⟨i, hi, pos, zero, step⟩ := pivotal
    refine ⟨i, hi, mul_lt_mul_of_pos_left ((vote_monotone p p' lt _ _ _).2 ?_) pos⟩
    rw [zero]
    rcases step with h | h
    · rw [h]
      exact (win_pivotal (a i)).1
    · rw [h]
      exact (win_pivotal (a i)).2

end OptimalQuartetRates
