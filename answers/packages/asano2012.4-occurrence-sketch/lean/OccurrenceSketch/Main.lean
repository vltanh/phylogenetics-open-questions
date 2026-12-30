module

public import OccurrenceSketch.Defs

@[expose] public section

open scoped BigOperators

namespace OccurrenceSketch

private theorem ordered_distance {a b cap : ℕ} (hab : a ≤ b) (hb : b ≤ cap) :
    (∑ j ∈ Finset.range cap, (occurrence a j - occurrence b j) ^ 2) = (b - a : ℕ) := by
  have hs : (Finset.range cap).filter (fun j => j ∈ Finset.range b \ Finset.range a) =
      Finset.range b \ Finset.range a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le hb, h⟩⟩
  calc
    _ = ∑ j ∈ Finset.range cap, if j ∈ Finset.range b \ Finset.range a then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases ha : j < a
      · have hjb : j < b := ha.trans_le hab
        simp [occurrence, ha, hjb]
      · by_cases hjb : j < b <;> norm_num [occurrence, ha, hjb]
    _ = _ := by
      rw [← Finset.sum_filter, hs, Finset.sum_const, Finset.card_sdiff_of_subset
        (Finset.range_subset_range.mpr hab)]
      simp

theorem occurrence_distance (a b cap : ℕ) (ha : a ≤ cap) (hb : b ≤ cap) :
    (∑ j ∈ Finset.range cap, (occurrence a j - occurrence b j) ^ 2) = (gapCount a b : ℤ) := by
  rcases le_total a b with hab | hba
  · rw [ordered_distance hab hb]
    simp [gapCount, Nat.sub_eq_zero_of_le hab]
  · calc
      _ = ∑ j ∈ Finset.range cap, (occurrence b j - occurrence a j) ^ 2 := by
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by
        rw [ordered_distance hba ha]
        simp [gapCount, Nat.sub_eq_zero_of_le hba]

theorem network_multiset_distance {C : Type} [Fintype C] (a b cap : C → ℕ)
    (ha : ∀ c, a c ≤ cap c) (hb : ∀ c, b c ≤ cap c) :
    (∑ c, ∑ j ∈ Finset.range (cap c), (occurrence (a c) j - occurrence (b c) j) ^ 2) =
      ∑ c, (gapCount (a c) (b c) : ℤ) := by
  exact Finset.sum_congr rfl (fun c _ => occurrence_distance _ _ _ (ha c) (hb c))

theorem simultaneous_failure_count {P Ω : Type} [DecidableEq Ω]
    (pairs : Finset P) (bad : P → Finset Ω) (budget : ℕ)
    (h : (∑ p ∈ pairs, (bad p).card) ≤ budget) :
    (pairs.biUnion bad).card ≤ budget := by
  classical
  exact Finset.card_biUnion_le.trans h

end OccurrenceSketch
