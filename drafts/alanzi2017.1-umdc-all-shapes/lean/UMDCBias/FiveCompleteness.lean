import UMDCBias.Five

/-! The 105-candidate reduction is proved from arbitrary valid five-leaf trees.
    Enumeration is not an extra restriction on the species search space. -/
namespace UMDCBias
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Tree

lemma valid_taxa_card_eq_tips {α : Type*} [DecidableEq α]
    (s : Tree α) (hs : s.Valid) : s.taxa.card = s.tips := by
  induction s with
  | leaf a => simp [taxa, tips]
  | node l r il ir =>
      rcases hs with ⟨hl, hr, hd⟩
      simp only [taxa, tips, Finset.card_union_of_disjoint hd, il hl, ir hr]

lemma height_lt_tips {α : Type*} (s : Tree α) : s.height < s.tips := by
  induction s with
  | leaf a => simp [height, tips]
  | node l r il ir =>
      have hl := l.tips_pos
      have hr := r.tips_pos
      rcases le_total l.height r.height with h | h
      · simp only [height, tips, max_eq_right h]; omega
      · simp only [height, tips, max_eq_left h]; omega

lemma canonical_taxa (s : Tree (Fin 5)) : s.canonical.taxa = s.taxa := by
  induction s with
  | leaf a => rfl
  | node l r il ir =>
      simp only [canonical]
      split_ifs <;> simp only [taxa, il, ir, Finset.union_comm]

lemma dc_canonical_species (g s : Tree (Fin 5)) : dc g s.canonical = dc g s := by
  induction s with
  | leaf a => rfl
  | node l r il ir =>
      simp only [canonical]
      split_ifs <;> simp only [dc, il, ir, canonical_taxa, Finset.union_comm,
        Nat.add_comm]

lemma umdc_canonical_species (g s : Tree (Fin 5)) :
    umdc g s.canonical = umdc g s := by
  unfold umdc
  simp only [dc_canonical_species]

end Tree

lemma mem_enumerateTrees (fuel : ℕ) (s : Tree (Fin 5))
    (hs : s.Valid) (height : s.height < fuel) :
    s ∈ enumerateTrees fuel s.taxa := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
      cases s with
      | leaf a => simp [enumerateTrees, Tree.taxa]
      | node l r =>
          rcases hs with ⟨hl, hr, hd⟩
          have hheight : 1 + max l.height r.height < fuel+1 := height
          have hleft : l.height < fuel := by have := le_max_left l.height r.height; omega
          have hright : r.height < fuel := by have := le_max_right l.height r.height; omega
          have hdiff : (l.taxa ∪ r.taxa) \ l.taxa = r.taxa := by
            ext a
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨ha | ha, hn⟩
              · exact False.elim (hn ha)
              · exact ha
            · intro ha
              exact ⟨Or.inr ha, fun hb => Finset.disjoint_left.mp hd hb ha⟩
          change Tree.node l r ∈ _ ∪ _
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨l.taxa, ?_, ?_⟩
          · exact Finset.mem_powerset.mpr Finset.subset_union_left
          · have hnonempty : l.taxa.Nonempty ∧ ((l.taxa ∪ r.taxa) \ l.taxa).Nonempty :=
              ⟨l.taxa_nonempty, by rw [hdiff]; exact r.taxa_nonempty⟩
            rw [if_pos hnonempty]
            refine Finset.mem_image.mpr ⟨(l,r), ?_, rfl⟩
            exact Finset.mem_product.mpr ⟨ih l hl hleft, by
              rw [hdiff]; exact ih r hr hright⟩

/-- This closed finite equality checks all root splits recursively, including
    every child order before canonicalization. -/
theorem five_enumeration_certificate :
    (enumerateTrees 5 Finset.univ).image Tree.canonical =
      Finset.univ.image fiveSpecies := by
  decide

/-- Every valid, fully labeled five-taxon tree is in the actual candidate table
    after changing only the immaterial order of children. -/
theorem five_species_complete (s : Tree (Fin 5)) (hs : s.Valid)
    (full : s.taxa = Finset.univ) :
    ∃ k : Fin 105, s.canonical = fiveSpecies k := by
  have ht : s.tips = 5 := by
    rw [← Tree.valid_taxa_card_eq_tips s hs, full]
    decide
  have hh : s.height < 5 := by simpa [ht] using Tree.height_lt_tips s
  have hm := mem_enumerateTrees 5 s hs hh
  rw [full] at hm
  have hc : s.canonical ∈ (enumerateTrees 5 Finset.univ).image Tree.canonical :=
    Finset.mem_image.mpr ⟨s, hm, rfl⟩
  rw [five_enumeration_certificate] at hc
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
  exact ⟨k, hk.symm⟩

theorem five_species_table_valid (k : Fin 105) :
    (fiveSpecies k).Valid ∧ (fiveSpecies k).taxa = Finset.univ ∧
      (fiveSpecies k).canonical = fiveSpecies k := by
  fin_cases k <;> decide

theorem five_species_table_distinct : Function.Injective fiveSpecies := by
  decide

theorem five_pseudo_table_valid (i : Fin 15) :
    (fivePseudo i).Valid ∧ (fivePseudo i).taxa = Finset.univ ∧
      (fivePseudo i).canonical = fivePseudo i := by
  fin_cases i <;> decide

lemma fiveExpected_canonical (w : Fin 15 → ℝ) (s : Tree (Fin 5)) :
    fiveExpected w s.canonical = fiveExpected w s := by
  simp only [fiveExpected, Tree.umdc_canonical_species]

end UMDCBias
