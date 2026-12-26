module

public import CappedRF.Defs

@[expose] public noncomputable section

namespace CappedRF

open scoped Classical BigOperators

private theorem hierarchy_mono {α : Type*} [Fintype α] [DecidableEq α]
    {S T : Finset (Finset α)} (hST : S ⊆ T) (hT : Hierarchy T) : Hierarchy S :=
  ⟨fun a ha => hT.1 a (hST ha), fun a ha b hb => hT.2 a (hST ha) b (hST hb)⟩

theorem cover_recovers_maximal {α : Type*} [Fintype α] [DecidableEq α]
    (U H M : Finset (Finset α)) (hM : MaximalObserved U M)
    (hvalid : ∀ a ∈ U, 2 ≤ a.card ∧ a ≠ Finset.univ)
    (hcover : ∀ a ∈ U \ H, ∀ b ∈ U \ H, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) :
    M = (M ∩ H) ∪ (U \ H).filter (fun a => ∀ b ∈ M ∩ H, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b) := by
  have symm : ∀ {a b : Finset α}, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b →
      b ⊆ a ∨ a ⊆ b ∨ Disjoint b a := by
    rintro a b (e | e | e)
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e.symm)
  ext a
  constructor
  · intro ha
    by_cases h : a ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hM.1 ha, h⟩, fun b hb => hM.2.1.2 _ ha _ (Finset.mem_inter.mp hb).1⟩)
  · intro ha
    rcases Finset.mem_union.mp ha with hin | hout
    · exact (Finset.mem_inter.mp hin).1
    · obtain ⟨hUH, hc⟩ := Finset.mem_filter.mp hout
      have haU := (Finset.mem_sdiff.mp hUH).1
      have compatible (b : Finset α) (hb : b ∈ M) : a ⊆ b ∨ b ⊆ a ∨ Disjoint a b := by
        by_cases h : b ∈ H
        · exact hc b (Finset.mem_inter.mpr ⟨hb, h⟩)
        · exact hcover a hUH b (Finset.mem_sdiff.mpr ⟨hM.1 hb, h⟩)
      have hi : Hierarchy (insert a M) := by
        constructor
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hvalid _ haU
          · exact hM.2.1.1 _ hb
        · intro b hb c hc
          rcases Finset.mem_insert.mp hb with hba | hb
          · subst b
            rcases Finset.mem_insert.mp hc with hca | hc
            · subst c
              exact Or.inl Finset.Subset.rfl
            · exact compatible _ hc
          · rcases Finset.mem_insert.mp hc with hca | hc
            · subst c
              exact symm (compatible _ hb)
            · exact hM.2.1.2 _ hb _ hc
      have he := hM.2.2 _ (Finset.subset_insert _ _) (Finset.insert_subset_iff.mpr ⟨haU, hM.1⟩) hi
      rw [← he]
      exact Finset.mem_insert_self _ _

theorem rf_of_overlap {α : Type*} [DecidableEq α] (T U : Finset (Finset α)) :
    rf T U = (T.card : ℤ) + U.card - 2 * (T ∩ U).card := by
  have ht := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left : T ∩ U ⊆ T)
  have hu := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_right : T ∩ U ⊆ U)
  have hst : T \ (T ∩ U) = T \ U := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsu : U \ (T ∩ U) = U \ T := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [hst] at ht
  rw [hsu] at hu
  have ht' := congrArg (fun n : ℕ => (n : ℤ)) ht
  have hu' := congrArg (fun n : ℕ => (n : ℤ)) hu
  push_cast at ht' hu'
  unfold rf
  omega

private theorem observed_mono {α : Type*} [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (i : Fin r) : trees i ⊆ observed trees :=
  fun _ ha => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩

theorem binary_risk_mono {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) {T U : Finset (Finset α)} (hT : Binary T) (hU : Binary U)
    (hseen : T ∩ observed trees ⊆ U ∩ observed trees) :
    weightedLoss trees w C U ≤ weightedLoss trees w C T := by
  have hcard : T.card = U.card := by
    have ht := hT.2
    have hu := hU.2
    omega
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply min_le_min_left
  have hi : T ∩ trees i ⊆ U ∩ trees i := by
    intro a ha
    obtain ⟨ht, hi⟩ := Finset.mem_inter.mp ha
    have hUo := hseen (Finset.mem_inter.mpr ⟨ht, observed_mono trees i hi⟩)
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hUo).1, hi⟩
  have hrf : rf U (trees i) ≤ rf T (trees i) := by
    rw [rf_of_overlap, rf_of_overlap, hcard]
    have hh := Finset.card_le_card hi
    omega
  exact_mod_cast hrf

private theorem maximal_extension {α : Type*} [Fintype α] [DecidableEq α]
    (U S : Finset (Finset α)) (hs : S ⊆ U) (hS : Hierarchy S) :
    ∃ M, S ⊆ M ∧ MaximalObserved U M := by
  let candidates := U.powerset.filter fun M => S ⊆ M ∧ Hierarchy M
  have hs' : S ∈ candidates := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hs, Finset.Subset.rfl, hS⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image candidates (fun M => M.card) ⟨S, hs'⟩
  obtain ⟨hMu, hSM, hHM⟩ := Finset.mem_filter.mp hM
  refine ⟨M, hSM, Finset.mem_powerset.mp hMu, hHM, ?_⟩
  intro V hMV hVu hV
  exact (Finset.eq_of_subset_of_card_le hMV (hmax V (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hVu, hSM.trans hMV, hV⟩))).symm

theorem maximalOptimum_of_completion {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (trees : Fin r → Finset (Finset α)) (w : Fin r → ℝ) (hw : ∀ i, 0 ≤ w i)
    (C : ℝ) (hcomplete : ∀ M : Finset (Finset α), Hierarchy M → ∃ V, Binary V ∧ M ⊆ V) :
    ∃ T : Finset (Finset α), Binary T ∧
      MaximalObserved (observed trees) (T ∩ observed trees) ∧
      ∀ V, Binary V → weightedLoss trees w C T ≤ weightedLoss trees w C V := by
  let B : Finset (Finset (Finset α)) := Finset.univ.filter Binary
  obtain ⟨V, hV, _⟩ := hcomplete ∅ (by simp [Hierarchy])
  have hB : B.Nonempty := ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩⟩
  obtain ⟨T, hT, hopt⟩ := Finset.exists_min_image B (weightedLoss trees w C) hB
  have hTB := (Finset.mem_filter.mp hT).2
  let U := observed trees
  obtain ⟨M, hTM, hM⟩ := maximal_extension U (T ∩ U) Finset.inter_subset_right
    (hierarchy_mono Finset.inter_subset_left hTB.1)
  obtain ⟨T', hT'B, hMT'⟩ := hcomplete M hM.2.1
  have he : T' ∩ U = M := hM.2.2 _ (Finset.subset_inter hMT' hM.1)
    Finset.inter_subset_right (hierarchy_mono Finset.inter_subset_left hT'B.1)
  refine ⟨T', hT'B, he ▸ hM, ?_⟩
  intro V hv
  refine (binary_risk_mono trees w hw C hTB hT'B ?_).trans
    (hopt V (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  exact he ▸ hTM

end CappedRF
