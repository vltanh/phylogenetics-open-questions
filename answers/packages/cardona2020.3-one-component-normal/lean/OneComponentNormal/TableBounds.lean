module

public import OneComponentNormal.Boundary

@[expose] public noncomputable section

namespace OneComponentNormal.Core

open Finset

theorem split_terms (d : ℕ) :
    (∑ l ∈ range (d + 1), ∑ _r ∈ range (d - l + 1), 1) = (d + 2).choose 2 := by
  simp only [sum_const, card_range, smul_eq_mul, mul_one]
  have he := sum_range_reflect (fun i => i + 1) (d + 1)
  simp only [Nat.add_sub_cancel] at he
  rw [he]
  clear he
  induction d with
  | zero => decide
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (d + 2) 1, Nat.choose_one_right, add_comm]

theorem terms_per_side (k : ℕ) :
    (∑ d ∈ range (k + 1), (d + 2).choose 2) = (k + 3).choose 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ (k + 3) 2, add_comm]

/-- `cor:summands` The full rectangle has an exact number of innermost summands. -/
theorem table_summands (m k : ℕ) :
    (∑ o ∈ range (m + 1), ∑ d ∈ range (k + 1), ∑ _a ∈ Ico 1 o,
      ∑ l ∈ range (d + 1), ∑ _r ∈ range (d - l + 1), 1) =
      m.choose 2 * (k + 3).choose 3 := by
  simp only [split_terms]
  simp only [sum_const, Nat.card_Ico, smul_eq_mul, ← mul_sum,
    terms_per_side, ← sum_mul]
  apply congrArg (· * (k + 3).choose 3)
  induction m with
  | zero => decide
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ m 1, Nat.choose_one_right,
      Nat.succ_sub_one, add_comm]

theorem nonempty_paired (o d : ℕ) (ho : 2 ≤ o) : 0 < scalarCount o 0 d := by
  induction o using Nat.strong_induction_on generalizing d with
  | ind o ih =>
    rw [root_sum]
    apply Nat.add_pos_right
    unfold forkTotal
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, mem_Ico.mpr ⟨by decide, by omega⟩, ?_⟩
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_self, forkCell]
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, ?_⟩
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, zero_add]
    refine Nat.mul_pos ?_ ?_
    · rw [single_leaf, ite_eq_left rfl]
      exact Nat.factorial_pos _
    · by_cases hs : o - 1 = 1
      · rw [hs, single_leaf, ite_eq_left rfl]
        exact Nat.factorial_pos _
      rw [single_factor]
      have hv : 2 * (o - 1) + 2 * 0 - 1 = (2 * (o - 1) - 2) + 1 := by omega
      rw [hv]
      exact Nat.mul_pos (Nat.ascFactorial_pos ..) (ih _ (by omega) 0 (by omega))

/-- `cor:feasible` The graph count is positive exactly at the feasible taxon and reticulation counts. -/
theorem graph_positive (X : Finset ℕ) (k : ℕ) :
    0 < Network.graphCount X k ↔ (X.card = 1 ∧ k = 0) ∨ k + 2 ≤ X.card := by
  rw [Network.graph_count, networkCount_eq_choose_mul]
  by_cases h : k + 2 ≤ X.card
  · exact iff_of_true (Nat.mul_pos (Nat.choose_pos (by omega))
      (nonempty_paired _ _ (by omega))) (Or.inr h)
  by_cases h₁ : X.card - k = 1
  · rw [h₁, single_leaf]
    by_cases hk : k = 0
    · subst k
      rw [Nat.sub_zero] at h₁
      simp [h₁]
    · simp [hk, h]
  · rw [show X.card - k = 0 by omega, scalarCount_zero, mul_zero]
    omega

end OneComponentNormal.Core
