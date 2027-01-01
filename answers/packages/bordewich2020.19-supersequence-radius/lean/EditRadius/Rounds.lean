module

public import EditRadius.Types

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem B** (`ext:sample`). Iteration on remaining indices preserves the number of failures up to the threshold. -/
theorem repeat_sample {I : Type} (T : I → Word) (b : I → ℕ) (C : ℕ)
    (one : ∀ F : Finset I, ∃ S ⊆ F, S.card ≤ C ∧ ∀ X, (∀ i ∈ S, lev (T i) X ≤ b i) →
      ∀ i ∈ F, lev (T i) X ≤ b i) (F : Finset I) (m : ℕ) :
    ∃ S ⊆ F, S.card ≤ m*C ∧ ∀ X, m ≤ (violations T b X S).card ∨
      violations T b X S = violations T b X F := by
  classical
  induction m generalizing F with
  | zero => exact ⟨∅, by simp⟩
  | succ m ih =>
    obtain ⟨S,sub,size,accept⟩ := one F
    obtain ⟨R,res,bound,hit⟩ := ih (F \ S)
    have all : R ∪ S ⊆ F := union_subset (res.trans sdiff_subset) sub
    have dis : Disjoint R S := disjoint_of_subset_left res disjoint_sdiff_self_left
    refine ⟨R ∪ S, all, ?_, fun X => ?_⟩
    · rw [card_union_of_disjoint dis, Nat.succ_mul]
      exact Nat.add_le_add bound size
    have join (A : Finset I) : violations T b X (A ∪ S) =
        violations T b X A ∪ violations T b X S := filter_union ..
    rcases hit X with many | same
    · rcases (violations T b X S).eq_empty_or_nonempty with empty | fail
      · have good := accept X fun i hi => le_of_not_gt (filter_eq_empty_iff.mp empty hi)
        right
        exact (filter_eq_empty_iff.mpr fun i hi => not_lt.mpr (good i (all hi))).trans
          (filter_eq_empty_iff.mpr fun i hi => not_lt.mpr (good i hi)).symm
      left
      have sep : Disjoint (violations T b X R) (violations T b X S) := disjoint_filter_filter dis
      rw [join, card_union_of_disjoint sep]
      exact Nat.add_le_add many (card_pos.mpr fail)
    · right
      rw [join, same, ← join, sdiff_union_of_subset sub]

end EditRadius
