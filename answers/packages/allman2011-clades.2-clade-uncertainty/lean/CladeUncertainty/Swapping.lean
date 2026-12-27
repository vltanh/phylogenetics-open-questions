import CladeUncertainty.Defs

namespace CladeUncertainty
open Finset

variable {α : Type*} [DecidableEq α]

theorem swapSet_involutive (a b : α) (D : Finset α) :
    swapSet a b (swapSet a b D) = D := by
  simp [swapSet, image_image, Function.comp_def, Equiv.swap_apply_self]

theorem swapSet_injective (a b : α) : Function.Injective (swapSet a b) := by
  intro D E h
  simpa only [swapSet_involutive] using congrArg (swapSet a b) h

theorem mem_swapSet_left (a b : α) (D : Finset α) :
    a ∈ swapSet a b D ↔ b ∈ D := by
  have h := (Equiv.swap a b).injective.mem_finset_image (s := D) (a := b)
  simpa [swapSet, Equiv.swap_apply_right] using h

theorem mem_swapSet_right (a b : α) (D : Finset α) :
    b ∈ swapSet a b D ↔ a ∈ D := by
  have h := (Equiv.swap a b).injective.mem_finset_image (s := D) (a := a)
  simpa [swapSet, Equiv.swap_apply_left] using h

theorem swapFamily_involutive (a b : α) (H : Finset (Finset α)) :
    swapFamily a b (swapFamily a b H) = H := by
  simp [swapFamily, image_image, Function.comp_def, swapSet_involutive]

theorem swapped_hits (H : Finset (Finset α)) (keep : Finset α → Bool) (a b : α)
    (fixed : ∀ D, keep (swapSet a b D) = keep D) :
    hits (swapFamily a b H) keep a b = (hits H keep b a).image (swapSet a b) := by
  ext D
  simp only [hits, swapFamily, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨E, hE, rfl⟩, hkeep, ha, hb⟩
    refine ⟨E, ⟨hE, ?_, ?_, ?_⟩, rfl⟩
    · simpa only [fixed] using hkeep
    · exact (mem_swapSet_left a b E).mp ha
    · exact fun h => hb ((mem_swapSet_right a b E).mpr h)
  · rintro ⟨E, ⟨hE, hkeep, hb, ha⟩, rfl⟩
    refine ⟨⟨E, hE, rfl⟩, ?_, (mem_swapSet_left a b E).mpr hb, ?_⟩
    · simpa only [fixed] using hkeep
    · exact fun h => ha ((mem_swapSet_right a b E).mp h)

/-- Exchanging the two lineage labels negates the entire clade contrast. -/
theorem contrast_swap (H : Finset (Finset α)) (keep : Finset α → Bool) (a b : α)
    (fixed : ∀ D, keep (swapSet a b D) = keep D) :
    contrast (swapFamily a b H) keep a b = -contrast H keep a b := by
  have rev : ∀ D, keep (swapSet b a D) = keep D := by
    simpa [swapSet, Equiv.swap_comm] using fixed
  have family : swapFamily a b H = swapFamily b a H := by
    have hswap : swapSet a b = swapSet b a := by
      funext D
      unfold swapSet
      rw [Equiv.swap_comm a b]
    simp only [swapFamily, hswap]
  unfold contrast
  rw [swapped_hits H keep a b fixed]
  rw [family, swapped_hits H keep b a rev]
  rw [card_image_of_injective _ (swapSet_injective a b),
    card_image_of_injective _ (swapSet_injective b a)]
  omega

theorem contrast_self (H : Finset (Finset α)) (keep : Finset α → Bool) (a : α) :
    contrast H keep a a = 0 := by simp [contrast]

/-- Clades formed before the ancestral boundary are inside A or outside A;
none contributes to a contrast that also requires nonempty outside taxa. -/
theorem prefix_hits_empty (P : Finset (Finset α)) (A C : Finset α)
    (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A)
    («prefix» : ∀ D ∈ P, D ⊆ A ∨ Disjoint D A) :
    hits P (outsideSelector A C) a b = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro D hD
  obtain ⟨hP, hkeep, hmem, _⟩ := mem_filter.mp hD
  have eq : D \ A = C := by
    simpa only [outsideSelector, decide_eq_true_eq] using hkeep
  rcases «prefix» D hP with sub | dis
  · obtain ⟨c, hc⟩ := nonempty
    have bad : c ∈ D \ A := eq.symm ▸ hc
    exact (mem_sdiff.mp bad).2 (sub (mem_sdiff.mp bad).1)
  · exact disjoint_left.mp dis hmem ha

theorem clade_score_prefix (P H : Finset (Finset α)) (A C : Finset α)
    (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A)
    («prefix» : ∀ D ∈ P, D ⊆ A ∨ Disjoint D A) :
    cladeScore (P ∪ H) A C a b = cladeScore H A C a b := by
  have hp := prefix_hits_empty P A C nonempty a b ha «prefix»
  have hm := prefix_hits_empty P A C nonempty b a hb «prefix»
  unfold cladeScore contrast
  have split (x y : α) : hits (P ∪ H) (outsideSelector A C) x y =
      hits P (outsideSelector A C) x y ∪ hits H (outsideSelector A C) x y := by
    simp only [hits, filter_union]
  rw [split, split, hp, hm, empty_union, empty_union]

section Blocks
variable {ι : Type*} [DecidableEq ι]

theorem mem_expand_iff (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (i : ι) (a : α) (ha : a ∈ blocks i) (D : Finset ι) :
    a ∈ expand blocks D ↔ i ∈ D := by
  simp only [expand, mem_biUnion]
  constructor
  · rintro ⟨j, hj, haj⟩
    by_cases eq : j = i
    · simpa only [eq] using hj
    · exact False.elim (disjoint_left.mp (disjoint j i eq) haj ha)
  · intro hi
    exact ⟨i, hi, ha⟩

theorem expand_injective (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) : Function.Injective (expand blocks) := by
  intro D E same
  ext i
  obtain ⟨a, ha⟩ := nonempty i
  rw [← mem_expand_iff blocks disjoint i a ha D,
    ← mem_expand_iff blocks disjoint i a ha E, same]

/-- The outside taxa of a union of entering blocks are unaffected when two
blocks contained in A exchange positions. Their sizes need not agree. -/
theorem expand_swap_outside (blocks : ι → Finset α) (A : Finset α) (i j : ι)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A) (D : Finset ι) :
    expand blocks (swapSet i j D) \ A = expand blocks D \ A := by
  ext a
  simp only [mem_sdiff]
  by_cases ha : a ∈ A
  · simp [ha]
  · have hai : a ∉ blocks i := fun hm => ha (hi hm)
    have haj : a ∉ blocks j := fun hm => ha (hj hm)
    have outside (k : ι) : a ∈ blocks (Equiv.swap i j k) ↔ a ∈ blocks k := by
      by_cases ki : k = i
      · subst k
        simp [Equiv.swap_apply_left, hai, haj]
      by_cases kj : k = j
      · subst k
        simp [Equiv.swap_apply_right, hai, haj]
      rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    simp only [expand, swapSet, mem_biUnion, mem_image, ha, not_false_eq_true, and_true]
    constructor
    · rintro ⟨k, ⟨l, hl, rfl⟩, hak⟩
      exact ⟨l, hl, (outside l).mp hak⟩
    · rintro ⟨k, hk, hak⟩
      exact ⟨Equiv.swap i j k, ⟨k, hk, rfl⟩, (outside k).mpr hak⟩

theorem expanded_selector_fixed (blocks : ι → Finset α) (A C : Finset α)
    (i j : ι) (hi : blocks i ⊆ A) (hj : blocks j ⊆ A) (D : Finset ι) :
    expandedSelector blocks A C (swapSet i j D) = expandedSelector blocks A C D := by
  simp only [expandedSelector, outsideSelector, expand_swap_outside blocks A i j hi hj]

theorem expanded_hits (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j) :
    hits (H.image (expand blocks)) (outsideSelector A C) a b =
      (hits H (expandedSelector blocks A C) i j).image (expand blocks) := by
  ext D
  simp only [hits, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨E, hE, rfl⟩, hk, hA, hB⟩
    exact ⟨E, ⟨hE, hk, (mem_expand_iff blocks disjoint i a ha E).mp hA,
      fun h => hB ((mem_expand_iff blocks disjoint j b hb E).mpr h)⟩, rfl⟩
  · rintro ⟨E, ⟨hE, hk, hI, hJ⟩, rfl⟩
    exact ⟨⟨E, hE, rfl⟩, hk, (mem_expand_iff blocks disjoint i a ha E).mpr hI,
      fun h => hJ ((mem_expand_iff blocks disjoint j b hb E).mp h)⟩

/-- Counts in the expanded gene hierarchy are exactly counts on the block
hierarchy; arbitrary descendant-block sizes are allowed. -/
theorem expanded_contrast (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j) :
    cladeScore (H.image (expand blocks)) A C a b =
      contrast H (expandedSelector blocks A C) i j := by
  unfold cladeScore contrast
  rw [expanded_hits blocks disjoint nonempty H A C i j a b ha hb,
    expanded_hits blocks disjoint nonempty H A C j i b a hb ha]
  rw [card_image_of_injective _ (expand_injective blocks disjoint nonempty),
    card_image_of_injective _ (expand_injective blocks disjoint nonempty)]

theorem expanded_block_swap (blocks : ι → Finset α) (disjoint : DisjointBlocks blocks)
    (nonempty : ∀ i, (blocks i).Nonempty) (H : Finset (Finset ι))
    (A C : Finset α) (i j : ι) (a b : α) (ha : a ∈ blocks i) (hb : b ∈ blocks j)
    (hi : blocks i ⊆ A) (hj : blocks j ⊆ A) :
    cladeScore ((swapFamily i j H).image (expand blocks)) A C a b =
      -cladeScore (H.image (expand blocks)) A C a b := by
  rw [expanded_contrast blocks disjoint nonempty _ A C i j a b ha hb,
    expanded_contrast blocks disjoint nonempty H A C i j a b ha hb]
  exact contrast_swap H _ i j (expanded_selector_fixed blocks A C i j hi hj)

end Blocks
end CladeUncertainty
