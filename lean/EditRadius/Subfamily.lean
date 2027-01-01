module

public import EditRadius.Family
public import EditRadius.Rounds

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem B** (`ext:sample`). A bounded sublist preserves each truncated failure count simultaneously for all words. -/
theorem preserve_counts {I : Type} (T : I → Word) (b : I → ℕ) (r t : ℕ)
    (h : ∀ i, b i ≤ r) (F : Finset I) :
    ∃ S ⊆ F, S.card ≤ (t+1)*sampleBound r ∧ ∀ X,
      min (t+1) (violations T b X S).card = min (t+1) (violations T b X F).card := by
  obtain ⟨S,sub,size,hit⟩ := repeat_sample T b _ (single_sample T b r h) F (t+1)
  refine ⟨S,sub,size,fun X => ?_⟩
  have mono : (violations T b X S).card ≤ (violations T b X F).card :=
    card_le_card (filter_subset_filter _ sub)
  rcases hit X with big|same
  · rw [min_eq_left big, min_eq_left (big.trans mono)]
  rw [same]

end EditRadius
