module

public import StrictTransfer.Defs

@[expose] public section

namespace StrictTransfer.Proof
open Finset

variable {V : Type*} [PartialOrder V] {k : ℕ} (w : Word V k)

theorem calendar_order {gap : V → ℕ} (h : Calendar w gap) : Ordered w := by
  intro i j hij x y hx hy hyx
  have a := (h.2.2 i x hx).1
  have b := (h.2.2 j y hy).2 x hyx
  exact (not_lt_of_ge (a.trans hij)) b

variable [DecidableLT V]

theorem gap_spec (x : V) (n : ℕ) :
    firstGap w x ≤ n ↔ ∀ i y, Touch w i y → y < x → i.val < n := by
  unfold firstGap
  rw [Finset.sup_le_iff]
  constructor
  · intro h i y hy hyx
    have a := h i (mem_univ i)
    simp only [threshold, ite_eq_left (show (w i).1 < x ∨ (w i).2 < x from by
      rcases hy with rfl | rfl
      · exact Or.inl hyx
      · exact Or.inr hyx)] at a
    exact a
  · intro h i _
    unfold threshold
    split
    · rename_i a
      rcases a with a|a
      · exact h i _ (Or.inl rfl) a
      · exact h i _ (Or.inr rfl) a
    · exact Nat.zero_le _

theorem earliest (h : Ordered w) : Calendar w (firstGap w) := by
  refine ⟨fun x => (gap_spec w x k).2 fun i _ _ _ => i.isLt, ?_, ?_⟩
  · intro x y hxy
    have a := (gap_spec w y _).1 le_rfl
    exact (gap_spec w x _).2 fun i z hz hzx => a i z hz (lt_of_lt_of_le hzx hxy)
  · intro i x hx
    constructor
    · rw [gap_spec]
      intro j y hy hyx
      exact lt_of_not_ge fun hji => h i j hji x y hx hy hyx
    · intro y hxy
      exact (gap_spec w y _).1 le_rfl i x hx hxy

theorem gap_minimum {gap : V → ℕ} (h : Calendar w gap) : firstGap w ≤ gap := by
  intro x
  exact (gap_spec w x _).2 fun i y hy hyx => (h.2.2 i y hy).2 x hyx

theorem chronology : Ordered w ↔ ∃ gap, Calendar w gap := by
  exact ⟨fun h => ⟨_, earliest w h⟩, fun ⟨_,h⟩ => calendar_order w h⟩

end StrictTransfer.Proof
