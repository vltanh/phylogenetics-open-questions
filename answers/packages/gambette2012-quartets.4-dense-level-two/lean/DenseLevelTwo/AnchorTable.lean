module

public import DenseLevelTwo.AnchorDefs

@[expose] public section

namespace DenseLevelTwo

theorem anchor_layout_enumeration (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6)) : (a, b, c) ∈ allAnchorLayouts := by
  have hl : a.length + b.length + c.length = 6 := by simpa [Nat.add_assoc] using hp.length_eq
  apply List.mem_flatMap.mpr
  refine ⟨a ++ b ++ c, List.mem_permutations'.mpr hp, List.mem_flatMap.mpr ?_⟩
  refine ⟨a.length, List.mem_range.mpr (by omega), List.mem_map.mpr ?_⟩
  refine ⟨b.length, List.mem_range.mpr (by omega), ?_⟩
  unfold splitArms
  rw [show a ++ b ++ c = a ++ (b ++ c) from List.append_assoc .., List.take_left, List.drop_left,
    List.take_left, ← List.length_append, ← List.append_assoc, List.drop_left]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem thin_anchor_word_check (first : Anchor) :
    ((anchorWords.filter fun w => w.head? == some first).all thinWordGood) = true := by
  fin_cases first <;> decide +kernel

theorem thin_anchor_table_layouts :
    allAnchorLayouts.all thinGood = true := by
  apply List.all_eq_true.mpr
  intro layout hl
  obtain ⟨word, hw, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨i, hi, hl⟩ := List.mem_flatMap.mp hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
  cases eqw : word with
  | nil =>
    have hh := (List.mem_permutations'.mp hw).length_eq
    simp [eqw] at hh
  | cons head tail =>
    have hm : word ∈ anchorWords.filter (fun w => w.head? == some head) :=
      List.mem_filter.mpr ⟨hw, by simp [eqw]⟩
    have hword := List.all_eq_true.mp (thin_anchor_word_check head) _ hm
    simpa [eqw] using List.all_eq_true.mp (List.all_eq_true.mp hword i hi) j hj

theorem thin_anchor_accepted (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6)) :
    acceptsThinAnchorTable (a,b,c) = true ↔ (a,b,c) ∈ expectedAnchorLayouts := by
  have h := List.all_eq_true.mp thin_anchor_table_layouts _ (anchor_layout_enumeration _ _ _ hp)
  have he : acceptsThinAnchorTable (a,b,c) = expectedAnchorLayouts.contains (a,b,c) :=
    beq_iff_eq.mp h
  rw [he, List.contains_iff_mem]

private theorem expected_uses_pairs :
    expectedAnchorLayouts.all (fun (a,b,c) =>
      allowedPairs.contains a && allowedPairs.contains b && allowedPairs.contains c) = true := by
  decide

theorem thin_anchor_pairs (a b c : List Anchor)
    (hp : (a ++ b ++ c).Perm (List.finRange 6))
    (hq : acceptsThinAnchorTable (a,b,c) = true) :
    a ∈ allowedPairs ∧ b ∈ allowedPairs ∧ c ∈ allowedPairs := by
  have h := List.all_eq_true.mp expected_uses_pairs _ ((thin_anchor_accepted a b c hp).mp hq)
  simpa [and_assoc] using h

theorem intended_anchor_layout :
    acceptsThinAnchorTable ([0, 3], [1, 4], [2, 5]) = true := by
  decide

theorem thin_anchor_cell_multiplicity :
    ∀ s : Finset Anchor, s.card = 4 →
      (thinAnchorFinset.filter fun q => support q = s).card = 2 := by
  decide +kernel

end DenseLevelTwo
