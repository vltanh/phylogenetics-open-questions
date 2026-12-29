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
  classical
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

private def quintetSubsets : List (Finset (Fin 5)) :=
  (List.finRange 5).sublists.map List.toFinset

private lemma all_quintet_subsets (A : Finset (Fin 5)) : A ∈ quintetSubsets := by
  let chosen := (List.finRange 5).filter (fun a => a ∈ A)
  have hSub : chosen ∈ (List.finRange 5).sublists :=
    List.mem_sublists.mpr List.filter_sublist
  have hSet : chosen.toFinset = A := by
    ext a
    simp [chosen]
  exact List.mem_map.mpr ⟨chosen, hSub, hSet⟩

/-- Enumerate trees with the smallest label on the left at every split. -/
private def enumerateTreeList : ℕ → Finset (Fin 5) → List (Tree (Fin 5))
  | 0, _ => []
  | fuel+1, U =>
      (if U.card = 1 then
        ((List.finRange 5).filter (fun a => a ∈ U)).map Tree.leaf else []) ++
      quintetSubsets.flatMap fun A =>
        if A ⊆ U ∧ A.Nonempty ∧ (U \ A).Nonempty then
          (enumerateTreeList fuel A).flatMap fun l =>
            (enumerateTreeList fuel (U \ A)).filterMap fun r =>
              if l.firstLabel ≤ r.firstLabel then some (.node l r) else none
        else []

private lemma firstLabel_canonical (s : Tree (Fin 5)) :
    s.canonical.firstLabel = s.firstLabel := by
  induction s with
  | leaf a => rfl
  | node l r il ir =>
      simp only [Tree.canonical]
      split_ifs <;> simp [Tree.firstLabel, il, ir, min_comm]

private lemma mem_splitTreeList (fuel : ℕ) (l r : Tree (Fin 5))
    (hl : l.canonical ∈ enumerateTreeList fuel l.taxa)
    (hr : r.canonical ∈ enumerateTreeList fuel r.taxa)
    (hd : Disjoint l.taxa r.taxa) (hle : l.firstLabel ≤ r.firstLabel) :
    .node l.canonical r.canonical ∈ enumerateTreeList (fuel+1) (l.taxa ∪ r.taxa) := by
  have hdiff : (l.taxa ∪ r.taxa) \ l.taxa = r.taxa := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨ha | ha, hn⟩
      · exact False.elim (hn ha)
      · exact ha
    · intro ha
      exact ⟨Or.inr ha, fun hb => Finset.disjoint_left.mp hd hb ha⟩
  simp only [enumerateTreeList, List.mem_append]
  apply Or.inr
  refine List.mem_flatMap.mpr ⟨l.taxa, all_quintet_subsets l.taxa, ?_⟩
  have hsplit : l.taxa ⊆ l.taxa ∪ r.taxa ∧ l.taxa.Nonempty ∧ r.taxa.Nonempty :=
    ⟨Finset.subset_union_left, l.taxa_nonempty, r.taxa_nonempty⟩
  simp only [hdiff, if_pos hsplit]
  refine List.mem_flatMap.mpr ⟨l.canonical, hl, ?_⟩
  refine List.mem_filterMap.mpr ⟨r.canonical, hr, ?_⟩
  simp [firstLabel_canonical, hle]

private lemma mem_enumerateTreeList (fuel : ℕ) (s : Tree (Fin 5))
    (hs : s.Valid) (height : s.height < fuel) :
    s.canonical ∈ enumerateTreeList fuel s.taxa := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
      cases s with
      | leaf a => simp [enumerateTreeList, Tree.taxa, Tree.canonical]
      | node l r =>
          rcases hs with ⟨hl, hr, hd⟩
          have hheight : 1 + max l.height r.height < fuel+1 := height
          have hleft : l.height < fuel := by have := le_max_left l.height r.height; omega
          have hright : r.height < fuel := by have := le_max_right l.height r.height; omega
          change (if l.firstLabel ≤ r.firstLabel then .node l.canonical r.canonical
            else .node r.canonical l.canonical) ∈ enumerateTreeList (fuel+1) (l.taxa ∪ r.taxa)
          split_ifs with h
          · exact mem_splitTreeList fuel l r (ih l hl hleft) (ih r hr hright) hd h
          · simpa only [Finset.union_comm] using
              mem_splitTreeList fuel r l (ih r hr hright) (ih l hl hleft) hd.symm (le_of_not_ge h)

private theorem five_list_certificate :
    (enumerateTreeList 5 Finset.univ).all
        (List.ofFn fiveSpecies).contains = true := by
  decide +kernel

/-- Every valid, fully labeled five-taxon tree is in the actual candidate table
    after changing only the immaterial order of children. -/
theorem five_species_complete (s : Tree (Fin 5)) (hs : s.Valid)
    (full : s.taxa = Finset.univ) :
    ∃ k : Fin 105, s.canonical = fiveSpecies k := by
  have ht : s.tips = 5 := by
    rw [← Tree.valid_taxa_card_eq_tips s hs, full]
    decide
  have hh : s.height < 5 := by simpa [ht] using Tree.height_lt_tips s
  have hm := mem_enumerateTreeList 5 s hs hh
  rw [full] at hm
  have hc := List.all_eq_true.mp five_list_certificate s.canonical hm
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp (List.contains_iff_mem.mp hc)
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
