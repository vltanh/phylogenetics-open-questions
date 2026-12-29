module

public import FullTripletDP.Optimality

@[expose] public section

namespace FullTripletDP

private theorem choose_eq (n : ℕ) : choose2 n = n.choose 2 ∧ choose3 n = n.choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [choose2, choose3, Nat.choose_succ_succ, Nat.choose_succ_succ n 2,
        Nat.choose_one_right, ih.1, ih.2]
      exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem ordered_count (n : ℕ) : Fintype.card (Fin 3 ↪ Fin n) = 6 * choose3 n := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, (choose_eq n).2]
  rfl

private theorem same_sum (n : ℕ) (f : (Fin 3 ↪ Fin n) → ℝ)
    (i j : Fin 3 ↪ Fin n) :
    ∑ σ : Equiv.Perm (Fin n), f (σ • i) = ∑ σ : Equiv.Perm (Fin n), f (σ • j) := by
  obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_smul_eq_embedding i j
  exact (Equiv.sum_comp (Equiv.mulRight τ) (fun σ => f (σ • i))).symm.trans
    (Finset.sum_congr rfl fun σ _ => by simp [mul_smul])

private theorem row_sum (n : ℕ) (f : (Fin 3 ↪ Fin n) → ℝ)
    (i : Fin 3 ↪ Fin n) :
    (6 * choose3 n : ℝ) * (∑ σ : Equiv.Perm (Fin n), f (σ • i)) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ j, f j := by
  calc
    _ = ∑ _j : Fin 3 ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ • i) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ordered_count]
          push_cast
          rfl
    _ = ∑ j : Fin 3 ↪ Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ • j) :=
          Finset.sum_congr rfl fun j _ => same_sum n f i j
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j, f j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (MulAction.toPerm σ) f
    _ = _ := by simp [nsmul_eq_mul]

/-- Ordered triples record both orders of the cherry. Each triplet's weight
can be split arbitrarily between its two orders. -/
theorem relabel (n : ℕ) (f w : (Fin 3 ↪ Fin n) → ℝ)
    (total : ∑ j, f j = 2 * ((choose3 n : ℝ) + best n)) :
    ∃ σ : Equiv.Perm (Fin n),
      ((choose3 n : ℝ) + best n) * (∑ j, w j) ≤
        3 * choose3 n * (∑ j, w j * f (σ • j)) := by
  by_contra! h
  have bad := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun σ _ => h σ)
  have he : (6 * choose3 n : ℝ) *
      (∑ σ : Equiv.Perm (Fin n), ∑ j, w j * f (σ • j)) =
      (∑ j, w j) * (Fintype.card (Equiv.Perm (Fin n)) * (2 * ((choose3 n : ℝ) + best n))) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, mul_left_comm, row_sum, total]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bad
  linarith only [bad, he]

theorem worst_case (n : ℕ) (h : 3 ≤ n) :
    Chain n (best n) ∧
    (∀ f w : (Fin 3 ↪ Fin n) → ℝ, ∑ j, f j = 2 * ((choose3 n : ℝ) + best n) →
      ∃ σ : Equiv.Perm (Fin n), ((choose3 n : ℝ) + best n) * (∑ j, w j) ≤
        3 * choose3 n * (∑ j, w j * f (σ • j))) ∧
    ∀ t, LevelTwo n t → choose3 n + t ≤ choose3 n + best n := by
  obtain ⟨hchain, _, high⟩ := level_two_optimum n (by omega)
  exact ⟨hchain, relabel n, fun t ht => Nat.add_le_add_left (high t ht) _⟩

end FullTripletDP
