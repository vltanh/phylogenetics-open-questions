module
public import CompletionCosts.Optimum

@[expose] public noncomputable section
namespace CompletionCosts
open Finset

theorem retainsEligible {α : Type*} [DecidableEq α] (S g G : Tree α)
    (gene : (leafList g).Nodup) (comp : Completes S g G)
    (best : ∀ C ∈ clusters S, lineageCount G C = max 1 (lineageCount g (C ∩ labels g))) :
    eligible S g ⊆ splitSides G := by
  classical
  intro C hc
  obtain ⟨side, ok⟩ := mem_filter.mp hc
  obtain ⟨cl, size, ne⟩ := mem_filter.mp side
  have inside : C ⊆ labels G := by rw [comp.2.1]; exact label_subset cl
  have bound : lineageCount g (C ∩ labels g) ≤ 1 := by
    rcases ok with empty | kept
    · rw [empty]
      exact le_trans (coverBound g ∅ ∅ gene (empty_subset _) (by simp) (by simp)) (by simp)
    · exact ((lineageOne g _ gene inter_subset_right).mpr kept).le
  have one := (best C cl).trans (max_eq_left bound)
  exact mem_filter.mpr ⟨(lineageOne G C comp.1 inside).mp one, size, by rw [comp.2.1]; exact ne⟩

theorem onlyEligible {α : Type*} [DecidableEq α] (S g G : Tree α)
    (comp : Completes S g G) : splitSides S ∩ splitSides G ⊆ eligible S g := by
  classical
  intro C hc
  obtain ⟨hs, hg⟩ := mem_inter.mp hc
  refine mem_filter.mpr ⟨hs, ?_⟩
  by_cases emp : C ∩ labels g = ∅
  · exact Or.inl emp
  right
  rw [← comp.2.2]
  exact mem_erase.mpr ⟨emp, mem_image.mpr ⟨C, (mem_filter.mp hg).1, rfl⟩⟩

theorem retainAll {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup)
    (subset : labels g ⊆ labels S) :
    (∃ G : Tree α, Completes S g G ∧ splitSides S ∩ splitSides G = eligible S g) ∧
      ∀ G : Tree α, Completes S g G → splitSides S ∩ splitSides G ⊆ eligible S g := by
  obtain ⟨G, comp, ok⟩ := lineageAttains S g species gene subset
  refine ⟨⟨G, comp, Subset.antisymm (onlyEligible S g G comp) ?_⟩, onlyEligible S g⟩
  exact subset_inter (filter_subset _ _) (retainsEligible S g G gene comp ok)

theorem retainedPenalty {α : Type*} [DecidableEq α] (S g : Tree α)
    (species : (leafList S).Nodup) (gene : (leafList g).Nodup) (sub : labels g ⊆ labels S)
    (w : Finset α → ℝ) (nonneg : ∀ C, 0 ≤ w C) :
    ∃ G : Tree α, Completes S g G ∧
      (∑ A ∈ splitSides S \ splitSides G, w A) = ∑ A ∈ splitSides S \ eligible S g, w A ∧
      ∀ H : Tree α, Completes S g H →
        (∑ A ∈ splitSides S \ splitSides G, w A) ≤ ∑ A ∈ splitSides S \ splitSides H, w A := by
  obtain ⟨⟨G, comp, eq⟩, upper⟩ := retainAll S g species gene sub
  have forced : splitSides S \ splitSides G = splitSides S \ eligible S g := by
    rw [← eq]
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  refine ⟨G, comp, by rw [forced], ?_⟩
  intro H ok
  rw [forced]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nonneg i)
  intro A ha
  obtain ⟨mem, bad⟩ := mem_sdiff.mp ha
  exact mem_sdiff.mpr ⟨mem, fun h => bad (upper H ok (mem_inter.mpr ⟨mem, h⟩))⟩

end CompletionCosts
