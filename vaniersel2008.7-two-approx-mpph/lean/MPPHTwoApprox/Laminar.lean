import MPPHTwoApprox.Defs

namespace MPPHTwoApprox

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A laminar family of nonempty subsets of a nonempty finite set has at most
`2 * |U| - 1` members.  The proof splits at a largest proper member; no tree
representation or cardinality assertion is assumed. -/
theorem laminar_card {α : Type*} (U : Finset α) (hU : U.Nonempty)
    (F : Finset (Finset α))
    (hsub : ∀ A ∈ F, A.Nonempty ∧ A ⊆ U) (hlam : Laminar F) :
    F.card + 1 ≤ 2 * U.card := by
  classical
  suffices aux : ∀ n : ℕ, ∀ U : Finset α, U.card = n → U.Nonempty →
      ∀ F : Finset (Finset α),
      (∀ A ∈ F, A.Nonempty ∧ A ⊆ U) → Laminar F →
      F.card + 1 ≤ 2 * U.card from aux _ U rfl hU F hsub hlam
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn hU F hsub hlam
    let P := F.filter fun A => A ≠ U
    by_cases hP : P.Nonempty
    · obtain ⟨A, hAP, hmax⟩ := Finset.exists_max_image P Finset.card hP
      have hAF : A ∈ F := (Finset.mem_filter.mp hAP).1
      have hAne : A ≠ U := (Finset.mem_filter.mp hAP).2
      obtain ⟨hA, hAU⟩ := hsub A hAF
      have hAlt : A.card < n := by
        by_contra hh
        apply hAne
        apply Finset.eq_of_subset_of_card_le hAU
        omega
      let C := U \ A
      have hCeq : C.card + A.card = U.card :=
        Finset.card_sdiff_add_card_eq_card hAU
      have hC : C.Nonempty := by
        by_contra hh
        have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
        apply hAne
        apply Finset.Subset.antisymm hAU
        intro x hx
        by_contra hxa
        have hxc : x ∈ C := Finset.mem_sdiff.mpr ⟨hx, hxa⟩
        simpa [he] using hxc
      have hClt : C.card < n := by
        have hapos : 0 < A.card := Finset.card_pos.mpr hA
        omega
      let FA := F.filter fun B => B ⊆ A
      let FC := F.filter fun B => B ⊆ C
      have hFA : FA.card + 1 ≤ 2 * A.card := by
        apply ih A.card hAlt A rfl hA FA
        · intro B hB
          obtain ⟨hBF, hBA⟩ := Finset.mem_filter.mp hB
          exact ⟨(hsub B hBF).1, hBA⟩
        · intro B hB D hD
          exact hlam B (Finset.mem_filter.mp hB).1 D (Finset.mem_filter.mp hD).1
      have hFC : FC.card + 1 ≤ 2 * C.card := by
        apply ih C.card hClt C rfl hC FC
        · intro B hB
          obtain ⟨hBF, hBC⟩ := Finset.mem_filter.mp hB
          exact ⟨(hsub B hBF).1, hBC⟩
        · intro B hB D hD
          exact hlam B (Finset.mem_filter.mp hB).1 D (Finset.mem_filter.mp hD).1
      have cover : F ⊆ insert U (FA ∪ FC) := by
        intro B hB
        by_cases hBU : B = U
        · simp [hBU]
        · apply Finset.mem_insert_of_mem
          rcases hlam B hB A hAF with hBA | hAB | hd
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hBA⟩)
          · have hBP : B ∈ P := Finset.mem_filter.mpr ⟨hB, hBU⟩
            have hABeq : A = B := Finset.eq_of_subset_of_card_le hAB (hmax B hBP)
            exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hB, by simpa [hABeq]⟩)
          · apply Finset.mem_union_right
            apply Finset.mem_filter.mpr
            refine ⟨hB, ?_⟩
            intro x hx
            exact Finset.mem_sdiff.mpr
              ⟨(hsub B hB).2 hx, fun hxa => Finset.disjoint_left.mp hd hx hxa⟩
      have hcover := Finset.card_le_card cover
      have hinsert := Finset.card_insert_le U (FA ∪ FC)
      have hunion := Finset.card_union_le FA FC
      omega
    · have cover : F ⊆ {U} := by
        intro A hA
        have hAU : A = U := by
          by_contra hne
          exact hP ⟨A, Finset.mem_filter.mpr ⟨hA, hne⟩⟩
        simpa [hAU]
      have hcard : F.card ≤ 1 := by simpa using Finset.card_le_card cover
      have hpos : 0 < U.card := Finset.card_pos.mpr hU
      omega

end
end MPPHTwoApprox
