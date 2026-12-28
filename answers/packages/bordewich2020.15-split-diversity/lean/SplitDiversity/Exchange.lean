module
public import SplitDiversity.Transfer
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset

variable {α : Type} [DecidableEq α] {A B U : Finset α}

def reward (w : ℚ) (S Y : Finset α) := if (Y ∩ S).Nonempty then w else 0

theorem reward_transfer (w : ℚ) (h : 0 ≤ w) (S : Finset α) (A B U : Finset α)
    (p : (A ∩ S).Nonempty → (B ∩ S).Nonempty →
      (shift A B U ∩ S).Nonempty ∧ (shift B A U ∩ S).Nonempty) :
    reward w S A + reward w S B ≤ reward w S (shift A B U) + reward w S (shift B A U) := by
  have q : (shift A B U ∩ S).Nonempty ∨ (shift B A U ∩ S).Nonempty ↔
      (A ∩ S).Nonempty ∨ (B ∩ S).Nonempty := by
    rw [←union_nonempty,←union_nonempty,←union_inter_distrib_right,←union_inter_distrib_right,
      shift_union]
  unfold reward
  split_ifs <;> first | linarith | tauto

variable {n m : ℕ}

theorem split_reward (D : Sides n m) (j : Fin m) {Y : Finset (Fin n)} (ne : Y.Nonempty)
    (w : ℚ) : (if Hit D Y j then w else 0) + w =
      reward w (D j) Y + reward w (univ \ D j) Y := by
  have u : (Y ∩ D j).Nonempty ∨ (Y \ D j).Nonempty := by
    rw [←union_nonempty,union_comm,sdiff_union_inter];exact ne
  have c : Y ∩ (univ \ D j) = Y \ D j := by ext;simp
  unfold Hit reward
  rw [c]
  rcases u with p|p <;> by_cases e : (Y ∩ D j).Nonempty <;>
    by_cases f : (Y \ D j).Nonempty <;> simp_all
  exact add_comm _ _

theorem exchange (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (A B : Finset (Fin n)) (ne : B.Nonempty)
    (lt : B.card < A.card) :
    ∃ P Q : Finset (Fin n), P.card+1 = A.card ∧ Q.card = B.card+1 ∧
      P ∪ Q = A ∪ B ∧ P ∩ Q = A ∩ B ∧ score D w A + score D w B ≤ score D w P + score D w Q := by
  obtain ⟨U,c,d,h⟩ := transfer (full_weak weak) lt
  refine ⟨_,_,c,d,shift_union ..,shift_inter ..,?_⟩
  have a : A.Nonempty := card_pos.mp (Nat.zero_lt_of_lt lt)
  have b := card_pos.mpr ne
  have p : (shift A B U).Nonempty := card_pos.mp (by omega)
  have q : (shift B A U).Nonempty := card_pos.mp (by omega)
  unfold score
  simp only [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i mi
  have m := mem_image_of_mem D mi
  have x := reward_transfer _ (pos i) _ A B U (h (D i) (mem_union_left _ m))
  have y := reward_transfer _ (pos i) _ A B U (h (univ \ D i)
    (mem_union_right _ (mem_image_of_mem (fun S => univ \ S) m)))
  linarith only [x,y,split_reward D i a (w i),split_reward D i ne (w i),
    split_reward D i p (w i),split_reward D i q (w i)]

theorem diminishing (D : Sides n m) (w : Fin m → ℚ) (pos : ∀ i, 0 ≤ w i)
    (weak : Weak univ (univ.image D)) (f : ℕ → ℚ)
    (upper : ∀ Y : Finset (Fin n), Y.Nonempty → score D w Y ≤ f Y.card)
    (attain : ∀ k, 1 ≤ k → k ≤ n → ∃ Y, Y.card = k ∧ score D w Y = f k)
    (k l : ℕ) (hk : 1 ≤ k) (hl : l < n) (ord : k ≤ l) :
    f (l+1) - f l ≤ f (k+1) - f k := by
  obtain ⟨A,c,a⟩ := attain (l+1) (by omega) hl
  obtain ⟨B,d,b⟩ := attain k hk (by omega)
  obtain ⟨P,Q,p,q,_,_,le⟩ := exchange D w pos weak A B (card_pos.mp (by omega)) (by omega)
  have i := upper P (card_pos.mp (by omega))
  have j := upper Q (card_pos.mp (by omega))
  rw [show P.card = l by omega] at i
  rw [q,d] at j
  linarith

end SplitDiversity
