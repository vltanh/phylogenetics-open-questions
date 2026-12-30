import GlobalPruning.Defs

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem mem_active (x : Weight α) (s : Finset α) :
    s ∈ active x ↔ x s ≠ 0 := by simp [active]

 theorem laminar_subset {S T : Finset (Finset α)} (hT : Laminar T) (hST : S ⊆ T) :
    Laminar S := by
  intro a ha b hb
  exact hT a (hST ha) b (hST hb)

 theorem laminar_intersection {S : Finset (Finset α)} (hS : Laminar S) (L : Finset α) :
    Laminar (S.image (fun s => s ∩ L)) := by
  intro a ha b hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
  rcases hS s hs t ht with h | h | h
  · exact Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _))
  · exact Or.inr (Or.inl (Finset.inter_subset_inter h (Finset.Subset.refl _)))
  · exact Or.inr (Or.inr (h.mono Finset.inter_subset_left Finset.inter_subset_left))

/-- The edge preimages of a nonempty retained split form a chain. -/
 theorem fiber_comparable {S : Finset (Finset α)} (hS : Laminar S)
    {L t a b : Finset α} (ht : t.Nonempty)
    (ha : a ∈ fiber S L t) (hb : b ∈ fiber S L t) : a ⊆ b ∨ b ⊆ a := by
  obtain ⟨haS, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbS, hbL⟩ := Finset.mem_filter.mp hb
  rcases hS a haS b hbS with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨i, hi⟩ := ht
    have hia : i ∈ a := Finset.mem_inter.mp (haL.symm ▸ hi) |>.1
    have hib : i ∈ b := Finset.mem_inter.mp (hbL.symm ▸ hi) |>.1
    exact False.elim (Finset.disjoint_left.mp h hia hib)

/-- Sharp combinatorial bound: a pruning path has at most m+1 edges. -/
 theorem fiber_card_le {S : Finset (Finset α)} (hS : Laminar S)
    (L t : Finset α) (ht : t.Nonempty) :
    (fiber S L t).card ≤ missing L + 1 := by
  let I : Finset ℕ := Finset.Icc t.card (t.card + missing L)
  have hm : Set.MapsTo Finset.card (fiber S L t : Set (Finset α)) I := by
    intro s hs
    obtain ⟨_, hsL⟩ := Finset.mem_filter.mp hs
    have hid := Finset.card_sdiff_add_card_inter s L
    have hu : s \ L ⊆ Finset.univ \ L := by
      intro a ha
      simpa using (Finset.mem_sdiff.mp ha).2
    have hc := Finset.card_le_card hu
    rw [hsL] at hid
    change s.card ∈ I
    simp only [I, Finset.mem_Icc, missing]
    omega
  have hi : (fiber S L t : Set (Finset α)).InjOn Finset.card := by
    intro a ha b hb hab
    rcases fiber_comparable hS ht ha hb with h | h
    · exact Finset.eq_of_subset_of_card_le h (le_of_eq hab.symm)
    · exact (Finset.eq_of_subset_of_card_le h (le_of_eq hab)).symm
  have hc := Finset.card_le_card_of_injOn Finset.card hm hi
  simp only [I, Nat.card_Icc] at hc
  omega

@[simp] theorem prune_empty (L : Finset α) (x : Weight α) : prune L x ∅ = 0 := by
  simp [prune]

 theorem prune_nonnegative (L : Finset α) {x : Weight α}
    (hx : ∀ s, 0 ≤ x s) : ∀ t, 0 ≤ prune L x t := by
  intro t
  simp only [prune, PiLp.toLp_apply]
  split_ifs
  · exact Finset.sum_nonneg (fun s _ => by split_ifs <;> simp_all)
  · exact le_rfl

 theorem active_prune_subset (L : Finset α) (x : Weight α) :
    active (prune L x) ⊆ (active x).image (fun s => s ∩ L) := by
  intro t ht
  have ht0 : prune L x t ≠ 0 := (mem_active _ _).mp ht
  have htn : t.Nonempty := by
    by_contra h
    simp [prune, h] at ht0
  have hsum : (∑ s : Finset α, if s ∩ L = t then x s else 0) ≠ 0 := by
    simpa [prune, htn] using ht0
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  by_cases he : s ∩ L = t
  · exact Finset.mem_image.mpr ⟨s, (mem_active _ _).mpr (by simpa [he] using hs), he⟩
  · simp [he] at hs

 theorem prune_isTree (L : Finset α) {x : Weight α} (hx : IsTree x) :
    IsTree (prune L x) := by
  exact ⟨prune_nonnegative L hx.1, prune_empty L x,
    laminar_subset (laminar_intersection hx.2.2 L) (active_prune_subset L x)⟩

 theorem prune_sameOrthant (L : Finset α) {x y : Weight α}
    (hxy : SameOrthant x y) : SameOrthant (prune L x) (prune L y) := by
  apply laminar_subset (laminar_intersection hxy L)
  intro s hs
  rcases Finset.mem_union.mp hs with hx | hy
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (active_prune_subset L x hx)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_left _ ht, rfl⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (active_prune_subset L y hy)
    exact Finset.mem_image.mpr ⟨t, Finset.mem_union_right _ ht, rfl⟩

@[simp] theorem prune_zero (L : Finset α) : prune L (0 : Weight α) = 0 := by
  ext s
  simp [prune]

 theorem zero_isTree : IsTree (0 : Weight α) := by
  refine ⟨by simp, by simp, ?_⟩
  simp [Laminar, active]

 theorem sameOrthant_zero {x : Weight α} (hx : IsTree x) : SameOrthant x 0 := by
  simpa [SameOrthant, active] using hx.2.2

 theorem sameOrthant_comm {x y : Weight α} : SameOrthant x y ↔ SameOrthant y x := by
  simp [SameOrthant, Finset.union_comm]

 theorem sameOrthant_self {x : Weight α} (hx : IsTree x) : SameOrthant x x := by
  simpa [SameOrthant] using hx.2.2

end GlobalPruning
