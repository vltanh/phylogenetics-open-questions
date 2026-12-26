module
public import CompletionCosts.Step
public import CompletionCosts.Compose

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

private lemma build {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    ∃ G : Tree α, Completes S g G ∧
      ∀ C ∈ clusters S, lineageCount G C ≤ max 1 (lineageCount g (C ∩ labels g)) := by
  by_cases eq : labels g = labels S
  · refine ⟨g, ⟨gene, eq, restrictSelf g⟩, ?_⟩
    intro C hc
    rw [inter_eq_left.mpr (show C ⊆ labels g by rw [eq]; exact label_subset hc)]
    exact le_max_right _ _
  obtain ⟨x, hx⟩ := sdiff_nonempty.mpr
    (show ¬ labels S ⊆ labels g from fun h => eq (Subset.antisymm subset h))
  obtain ⟨xs, fresh⟩ := mem_sdiff.mp hx
  obtain ⟨H, nd, labs, res, good⟩ := insertOptimal S g x species gene subset xs fresh
  have hs : labels H ⊆ labels S := labs ▸ insert_subset xs subset
  have gh : labels g ⊆ labels H := by rw [labs]; exact subset_insert _ _
  have lt : (labels S).card - (labels H).card < (labels S).card - (labels g).card := by
    have hle := card_le_card hs
    rw [labs, card_insert_of_notMem fresh] at hle ⊢
    omega
  obtain ⟨G, comp, ok⟩ := build S H species nd hs
  refine ⟨G, completionTrans S H g G gh res comp, ?_⟩
  intro C hc
  exact (ok C hc).trans (max_le (le_max_left _ _) (good C hc))
termination_by (labels S).card - (labels g).card

theorem lineageAttains {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    ∃ G : Tree α, Completes S g G ∧
      ∀ C ∈ clusters S, lineageCount G C = max 1 (lineageCount g (C ∩ labels g)) := by
  obtain ⟨G, comp, ok⟩ := build S g species gene subset
  exact ⟨G, comp, fun C hc => le_antisymm (ok C hc)
    (lineageLower S g G species gene subset comp C hc)⟩

theorem mdcOptimal {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) (w : Finset α → ℝ) (nonneg : ∀ C, 0 ≤ w C) :
    ∃ G : Tree α, Completes S g G ∧
      mdcCost S G w = (∑ C ∈ (clusters S).erase (labels S),
        w C * ((max 1 (lineageCount g (C ∩ labels g)) : ℝ) - 1)) ∧
      ∀ H : Tree α, Completes S g H → mdcCost S G w ≤ mdcCost S H w := by
  obtain ⟨G, comp, best⟩ := lineageAttains S g species gene subset
  refine ⟨G, comp, ?_, ?_⟩
  · apply sum_congr rfl
    intro C hc
    rw [best C (mem_of_mem_erase hc)]
    push_cast
    rfl
  intro H hH
  apply sum_le_sum
  intro C hc
  have h := mem_of_mem_erase hc
  apply mul_le_mul_of_nonneg_left _ (nonneg C)
  apply sub_le_sub_right
  apply Nat.cast_le.mpr
  rw [best C h]
  exact lineageLower S g H species gene subset hH C h

end CompletionCosts
