import ReachableNJ.Matrix

namespace ReachableNJ
open scoped BigOperators

variable {α : Type*} [Fintype α]

theorem sum_bounds (f : α → ℚ) (B : ℚ) (h : ∀ i, -B ≤ f i ∧ f i ≤ B) :
    -(Fintype.card α : ℚ) * B ≤ ∑ i, f i ∧
      (∑ i, f i) ≤ (Fintype.card α : ℚ) * B := by
  constructor
  · have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_mul] using h'
  · have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h'

theorem row_expand_left (E : Matrix (Option α)) (M : ℚ) (b : Bool) :
    row (expand E M) (.inl b) = -M + ∑ i, E none (some i) := by
  cases b <;> simp [row, expand, Fintype.sum_sum_type, Fintype.sum_bool]

theorem row_expand_right (E : Matrix (Option α)) (M : ℚ)
    (h : HollowSymmetric E) (i : α) :
    row (expand E M) (.inr i) = 2 * E none (some i) + ∑ j, E (some i) (some j) := by
  simp [row, expand, Fintype.sum_sum_type, Fintype.sum_bool, h.2 (some i) none] <;> ring

theorem q_expand_pair (E : Matrix (Option α)) (M : ℚ) :
    qScore (expand E M) (.inl false) (.inl true) =
      -((Fintype.card α : ℚ) - 2) * M - 2 * ∑ i, E none (some i) := by
  rw [qScore, row_expand_left, row_expand_left]
  simp only [expand, Bool.false_eq_true, if_false, Fintype.card_sum, Fintype.card_bool,
    Nat.cast_add, Nat.cast_ofNat]
  ring

theorem q_expand_mixed (E : Matrix (Option α)) (M : ℚ)
    (h : HollowSymmetric E) (b : Bool) (i : α) :
    qScore (expand E M) (.inl b) (.inr i) =
      M + ((Fintype.card α : ℚ) - 2) * E none (some i) -
        (∑ j, E none (some j)) - ∑ j, E (some i) (some j) := by
  rw [qScore, row_expand_left, row_expand_right E M h]
  simp only [expand, Fintype.card_sum, Fintype.card_bool, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem q_expand_rest (E : Matrix (Option α)) (M : ℚ)
    (h : HollowSymmetric E) (i j : α) :
    qScore (expand E M) (.inr i) (.inr j) =
      (Fintype.card α : ℚ) * E (some i) (some j) -
        2 * E none (some i) - 2 * E none (some j) -
        (∑ t, E (some i) (some t)) - ∑ t, E (some j) (some t) := by
  rw [qScore, row_expand_right E M h, row_expand_right E M h]
  simp only [expand, Fintype.card_sum, Fintype.card_bool, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem forcing_magnitude (k B : ℚ) (hk : 3 ≤ k) (hB : 1 ≤ B) :
    0 < 8 * (k + 2) * B ∧
    (3 * k - 2) * B < (k - 1) * (8 * (k + 2) * B) ∧
    (5 * k + 4) * B < (k - 2) * (8 * (k + 2) * B) := by
  have hB0 : 0 ≤ B := by linarith
  have hkB : 0 ≤ k * B := mul_nonneg (by linarith) hB0
  have hM : 0 < 8 * (k + 2) * B :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hlarge : (5 * k + 4) * B < 8 * (k + 2) * B := by nlinarith
  have hfar := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ k - 2 by linarith) (le_of_lt hM)
  have hnear := mul_le_mul_of_nonneg_right (show (1 : ℚ) ≤ k - 1 by linarith) (le_of_lt hM)
  refine ⟨hM, ?_, ?_⟩ <;> nlinarith

theorem forces_expand (E : Matrix (Option α)) (B : ℚ)
    (hk : 3 ≤ Fintype.card α) (hB : 1 ≤ B)
    (hE : HollowSymmetric E) (hb : Bounded E B) :
    Forces (expand E (8 * ((Fintype.card α : ℚ) + 2) * B)) := by
  let k : ℚ := Fintype.card α
  let M : ℚ := 8 * (k + 2) * B
  have hkq : (3 : ℚ) ≤ k := by unfold k; exact_mod_cast hk
  have hB0 : 0 ≤ B := by linarith
  have hr := sum_bounds (fun i : α => E none (some i)) B (fun i => hb none (some i))
  have hm := forcing_magnitude k B hkq hB
  have hmix : ∀ (b : Bool) (i : α),
      qScore (expand E M) (.inl false) (.inl true) <
        qScore (expand E M) (.inl b) (.inr i) := by
    intro b i
    have hs := sum_bounds (fun j : α => E (some i) (some j)) B
      (fun j => hb (some i) (some j))
    have hi := mul_le_mul_of_nonneg_left (hb none (some i)).1
      (show (0 : ℚ) ≤ k - 2 by linarith)
    rw [q_expand_pair, q_expand_mixed E M hE]
    change -(k - 2) * M - 2 * (∑ i : α, E none (some i)) <
      M + (k - 2) * E none (some i) -
        (∑ j : α, E none (some j)) - ∑ j : α, E (some i) (some j)
    change -k * B ≤ _ ∧ _ ≤ k * B at hr hs
    change 0 < M ∧ (3 * k - 2) * B < (k - 1) * M ∧
      (5 * k + 4) * B < (k - 2) * M at hm
    nlinarith [hr.1, hs.2, hm.2.1]
  refine ⟨hmix false, hmix true, ?_⟩
  intro i j _
  have hsi := sum_bounds (fun t : α => E (some i) (some t)) B
    (fun t => hb (some i) (some t))
  have hsj := sum_bounds (fun t : α => E (some j) (some t)) B
    (fun t => hb (some j) (some t))
  have hij := mul_le_mul_of_nonneg_left (hb (some i) (some j)).1
    (show (0 : ℚ) ≤ k by linarith)
  have hi := (hb none (some i)).2
  have hj := (hb none (some j)).2
  rw [q_expand_pair, q_expand_rest E M hE]
  change -(k - 2) * M - 2 * (∑ i : α, E none (some i)) <
    k * E (some i) (some j) - 2 * E none (some i) - 2 * E none (some j) -
      (∑ t : α, E (some i) (some t)) - ∑ t : α, E (some j) (some t)
  change -k * B ≤ _ ∧ _ ≤ k * B at hr hsi hsj
  change 0 < M ∧ (3 * k - 2) * B < (k - 1) * M ∧
    (5 * k + 4) * B < (k - 2) * M at hm
  nlinarith [hr.1, hsi.2, hsj.2, hm.2.2]

end ReachableNJ
