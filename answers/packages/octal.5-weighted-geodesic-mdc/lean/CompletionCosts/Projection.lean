module
public import CompletionCosts.Basic

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem projectionBound {α : Type*} [DecidableEq α] (S G : Tree α)
    (U : Finset α) (inside : U ⊆ labels S) :
    let P := fun T : Tree α => (restrictClusters T U).filter fun A => 2 ≤ A.card ∧ A ≠ U
    (P S \ P G).card ≤ (splitSides S \ splitSides G).card := by
  intro P
  have sub : P S \ P G ⊆ (splitSides S \ splitSides G).image (fun A => A ∩ U) := by
    intro A h
    obtain ⟨ps, pg⟩ := mem_sdiff.mp h
    obtain ⟨mem, size, proper⟩ := mem_filter.mp ps
    obtain ⟨nonempty, image⟩ := mem_erase.mp mem
    obtain ⟨B, hb, rfl⟩ := mem_image.mp image
    refine mem_image.mpr ⟨B, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb, ?_, ?_⟩, ?_⟩, rfl⟩
    · exact le_trans size (card_le_card inter_subset_left)
    · intro hB
      exact proper (hB.symm ▸ inter_eq_right.mpr inside)
    · intro shared
      apply pg
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨nonempty, mem_image.mpr
        ⟨B, (mem_filter.mp shared).1, rfl⟩⟩, size, proper⟩
  exact (card_le_card sub).trans card_image_le

theorem placementDiameter {α : Type*} [DecidableEq α] (S G H : Tree α)
    (U : Finset α) (inside : U ⊆ labels S) (same : labels G = labels S)
    (D : ℕ) (nearG : (splitSides G \ splitSides S).card ≤ D)
    (nearH : (splitSides S \ splitSides H).card ≤ D) :
    let P := fun T : Tree α => (restrictClusters T U).filter fun A => 2 ≤ A.card ∧ A ≠ U
    (P G \ P H).card ≤ 2 * D := by
  intro P
  have cover : P G \ P H ⊆ (P G \ P S) ∪ (P S \ P H) := by
    intro A ha
    obtain ⟨mem, miss⟩ := mem_sdiff.mp ha
    by_cases s : A ∈ P S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨s, miss⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem, s⟩)
  have left : (P G \ P S).card ≤ D := (projectionBound G S U (by rw [same]; exact inside)).trans nearG
  have right : (P S \ P H).card ≤ D := (projectionBound S H U inside).trans nearH
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (by rw [two_mul]; exact Nat.add_le_add left right))

end CompletionCosts
