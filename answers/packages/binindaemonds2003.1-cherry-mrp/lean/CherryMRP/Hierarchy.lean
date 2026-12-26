import CherryMRP.Matching

namespace CherryMRP
noncomputable section
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem hierarchy_cherries_matching {X : Finset α} {H : Family α}
    (hH : IsHierarchy X H) : Matching (cherries X H) := by
  constructor
  · intro e he
    exact (mem_pairs.mp (Finset.mem_filter.mp he).1).2
  · intro e he f hf hne
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    rcases Finset.mem_filter.mp hf with ⟨hfX, hfH⟩
    have hec := (mem_pairs.mp heX).2
    have hfc := (mem_pairs.mp hfX).2
    rcases hH.2.2.2 e heH f hfH with h | h | h
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)))
    · exact False.elim (hne (Finset.eq_of_subset_of_card_le h (by omega)).symm)
    · exact h

theorem cherries_subset (X : Finset α) (H : Family α) : cherries X H ⊆ pairs X :=
  Finset.filter_subset _ _

theorem cherries_mem {X e : Finset α} {H : Family α} (he : e ∈ pairs X) :
    e ∈ cherries X H ↔ e ∈ H := by simp [cherries, he]

theorem mem_starMatching {X e : Finset α} {M : Family α} :
    e ∈ starMatching X M ↔
      e = X ∨ (∃ x ∈ X, ({x} : Finset α) = e) ∨ e ∈ M := by
  simp [starMatching, or_assoc]

theorem star_matching_hierarchy {X : Finset α} {M : Family α}
    (hX : X.Nonempty) (hMX : M ⊆ pairs X) (hM : Matching M) :
    IsHierarchy X (starMatching X M) := by
  have bound : ∀ A ∈ starMatching X M, A.Nonempty ∧ A ⊆ X := by
    intro A hA
    rcases mem_starMatching.mp hA with rfl | hs | hm
    · exact ⟨hX, Finset.Subset.refl _⟩
    · rcases hs with ⟨x, hx, rfl⟩
      exact ⟨Finset.singleton_nonempty x, by simpa using hx⟩
    · have hh := mem_pairs.mp (hMX hm)
      exact ⟨Finset.card_pos.mp (by rw [hh.2]; omega), hh.1⟩
  refine ⟨by simp [starMatching], ?_, bound, ?_⟩
  · intro x hx
    exact mem_starMatching.mpr (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  · intro A hA B hB
    rcases mem_starMatching.mp hA with rfl | hsA | hmA
    · exact Or.inr (Or.inl (bound B hB).2)
    · rcases hsA with ⟨x, hx, rfl⟩
      by_cases hxB : x ∈ B
      · exact Or.inl (by simpa using hxB)
      · exact Or.inr (Or.inr (by simpa using hxB))
    · rcases mem_starMatching.mp hB with rfl | hsB | hmB
      · exact Or.inl (bound A (mem_starMatching.mpr (Or.inr (Or.inr hmA)))).2
      · rcases hsB with ⟨x, hx, rfl⟩
        by_cases hxA : x ∈ A
        · exact Or.inr (Or.inl (by simpa using hxA))
        · exact Or.inr (Or.inr (by simpa using hxA))
      · by_cases hAB : A = B
        · exact Or.inl (hAB ▸ Finset.Subset.refl _)
        · exact Or.inr (Or.inr (hM.2 A hmA B hmB hAB))

/-- The coarsest witness adds precisely the matching's pair clusters. -/
theorem star_matching_cherries {X : Finset α} {M : Family α}
    (hn : 3 ≤ X.card) (hMX : M ⊆ pairs X) :
    cherries X (starMatching X M) = M := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
    have hec := (mem_pairs.mp heX).2
    rcases mem_starMatching.mp heH with hroot | hs | hM
    · subst e; omega
    · rcases hs with ⟨x, hx, hxe⟩
      rw [← hxe] at hec
      simp at hec
    · exact hM
  · intro he
    exact Finset.mem_filter.mpr ⟨hMX he, mem_starMatching.mpr (Or.inr (Or.inr he))⟩

theorem split_pairs_subset {X C : Finset α} (hCX : C ⊆ X) :
    splitPairs X C ⊆ pairs X := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · rcases mem_pairs.mp he with ⟨heC, hecard⟩
    exact mem_pairs.mpr ⟨heC.trans hCX, hecard⟩
  · rcases mem_pairs.mp he with ⟨heC, hecard⟩
    exact mem_pairs.mpr ⟨heC.trans Finset.sdiff_subset, hecard⟩

/-- Every cherry of a tree displaying C stays on one side of C. -/
theorem clade_cherries_split {X C : Finset α} {H : Family α}
    (hH : IsHierarchy X H) (hC : C ∈ H) (hc : 2 ≤ C.card) :
    cherries X H ⊆ splitPairs X C := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heX, heH⟩
  rcases mem_pairs.mp heX with ⟨hebound, hecard⟩
  rcases hH.2.2.2 e heH C hC with heC | hCe | hd
  · exact Finset.mem_union_left _ (mem_pairs.mpr ⟨heC, hecard⟩)
  · have heq : C = e := Finset.eq_of_subset_of_card_le hCe (by omega)
    exact Finset.mem_union_left _ (mem_pairs.mpr ⟨by simpa [heq], hecard⟩)
  · apply Finset.mem_union_right
    apply mem_pairs.mpr
    refine ⟨?_, hecard⟩
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨hebound hx, fun hxC => Finset.disjoint_left.mp hd hx hxC⟩

theorem with_clade_hierarchy {X C : Finset α} {M : Family α}
    (hX : X.Nonempty) (hC : C.Nonempty) (hCX : C ⊆ X)
    (hMsplit : M ⊆ splitPairs X C) (hM : Matching M) :
    IsHierarchy X (withClade X C M) := by
  have hMX := hMsplit.trans (split_pairs_subset hCX)
  have hH := star_matching_hierarchy hX hMX hM
  have compat : ∀ A ∈ starMatching X M, C ⊆ A ∨ A ⊆ C ∨ Disjoint C A := by
    intro A hA
    rcases mem_starMatching.mp hA with rfl | hs | hm
    · exact Or.inl hCX
    · rcases hs with ⟨x, hx, rfl⟩
      by_cases hxC : x ∈ C
      · exact Or.inr (Or.inl (by simpa using hxC))
      · exact Or.inr (Or.inr (by simpa using hxC))
    · rcases Finset.mem_union.mp (hMsplit hm) with hin | hout
      · exact Or.inr (Or.inl (mem_pairs.mp hin).1)
      · apply Or.inr; apply Or.inr
        apply Finset.disjoint_left.mpr
        intro x hxC hxA
        exact (Finset.mem_sdiff.mp ((mem_pairs.mp hout).1 hxA)).2 hxC
  refine ⟨by simp [withClade, hH.1], ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (hH.2.1 x hx)
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact ⟨hC, hCX⟩
    · exact hH.2.2.1 A hA
  · intro A hA B hB
    rcases Finset.mem_insert.mp hA with rfl | hAstar
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · exact Or.inl (Finset.Subset.refl _)
      · exact compat B hB
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · rcases compat A hAstar with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h.symm)
      · exact hH.2.2.2 A hAstar B hB

/-- A prescribed matching survives the addition of its noncrossing clade. -/
theorem matching_subset_with_clade_cherries {X C : Finset α} {M : Family α}
    (hMX : M ⊆ pairs X) : M ⊆ cherries X (withClade X C M) := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨hMX he, ?_⟩
  exact Finset.mem_insert_of_mem (mem_starMatching.mpr (Or.inr (Or.inr he)))

end
end CherryMRP
