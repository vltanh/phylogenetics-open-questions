module

public import LocusQuartets.RootModel
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace LocusQuartets.Root

/-- A bijective interpretation of the masks as finite sets of lineage indices. -/
abbrev lineages : ℕ ≃ Finset ℕ := Finset.equivBitIndices

theorem mem_lineages (i m : ℕ) : i ∈ lineages m ↔ m.testBit i = true := by
  simp [lineages]

theorem lineages_zero : lineages 0 = ∅ := by simp [lineages]

theorem lineages_nonempty (m : ℕ) : (lineages m).Nonempty ↔ 0 < m := by
  rw [← Finset.ne_empty_iff_nonempty, ← lineages_zero, Ne, lineages.injective.eq_iff,
    Nat.pos_iff_ne_zero]

theorem lineages_union (a b : ℕ) : lineages (a ||| b) = lineages a ∪ lineages b := by
  ext i
  simp only [Finset.mem_union, mem_lineages, Nat.testBit_or, Bool.or_eq_true]

theorem lineages_inter (a b : ℕ) : lineages (a &&& b) = lineages a ∩ lineages b := by
  ext i
  simp only [Finset.mem_inter, mem_lineages, Nat.testBit_and, Bool.and_eq_true]

theorem lineages_card (m : ℕ) : (lineages m).card = size m := by
  have h : lineages m = ((List.range (m.log2+1)).filter m.testBit).toFinset := by
    ext i
    simp only [mem_lineages, List.mem_toFinset, List.mem_filter, List.mem_range]
    refine ⟨fun hi => ⟨?_, hi⟩, And.right⟩
    have hm : m ≠ 0 := by
      rintro rfl
      simp at hi
    exact Nat.lt_succ_of_le ((Nat.le_log2 hm).mpr
      (Nat.two_pow_le_of_mem_bitIndices (Nat.mem_bitIndices.mpr hi)))
  rw [h, List.toFinset_card_of_nodup (List.nodup_range.filter _), size, List.countP_eq_length_filter]

private theorem or_add_and (a b : ℕ) : (a ||| b) + (a &&& b) = a + b := by
  have h := Finset.sum_union_inter (s₁ := lineages a) (s₂ := lineages b) (f := fun i => (2 : ℕ)^i)
  rw [← lineages_union, ← lineages_inter] at h
  simpa only [lineages, Finset.equivBitIndices_apply, Finset.sum_toFinset_bitIndices_two_pow] using h

theorem bit_disjoint (a b : ℕ) : Disjoint (lineages a) (lineages b) ↔ a &&& b = 0 := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← lineages_inter, ← lineages_zero, lineages.injective.eq_iff]

/-- Every unordered last merger has exactly one orientation in the sum.
The two nonempty sets of leaves are disjoint and exhaust the parent. -/
theorem mem_cuts {m a b : ℕ} :
    (a,b) ∈ cuts m ↔ 0 < a ∧ a < b ∧ Disjoint (lineages a) (lineages b) ∧
      lineages a ∪ lineages b = lineages m := by
  rw [bit_disjoint, ← lineages_union, lineages.injective.eq_iff]
  constructor
  · intro h
    obtain ⟨x, hx, hxy⟩ := List.mem_filterMap.mp h
    rw [List.mem_range] at hx
    simp only at hxy
    split at hxy
    next hc =>
      cases hxy
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
      have := or_add_and a (m - a)
      omega
    contradiction
  · rintro ⟨ha, hab, hd, hu⟩
    have := or_add_and a b
    refine List.mem_filterMap.mpr ⟨a, List.mem_range.mpr (by omega), ?_⟩
    simp only [show m - a = b by omega, hu, bne_iff_ne.mpr ha.ne', beq_self_eq_true,
      Bool.and_self, ite_true]

theorem cuts_nodup (m : ℕ) : (cuts m).Nodup := by
  apply List.Nodup.filterMap _ List.nodup_range
  intro a a' b h h'
  simp only [Option.mem_def] at h h'
  split at h <;> split at h' <;> cases h <;> cases h'
  rfl

theorem cut_sizes {m a b : ℕ} (h : (a,b) ∈ cuts m) :
    0 < size a ∧ 0 < size b ∧ size a + size b = size m := by
  obtain ⟨ha, hab, hd, hu⟩ := mem_cuts.mp h
  rw [← lineages_card, ← lineages_card, ← lineages_card, ← hu,
    Finset.card_union_of_disjoint hd, Finset.card_pos, Finset.card_pos,
    lineages_nonempty, lineages_nonempty]
  exact ⟨ha, ha.trans hab, rfl⟩

end LocusQuartets.Root
