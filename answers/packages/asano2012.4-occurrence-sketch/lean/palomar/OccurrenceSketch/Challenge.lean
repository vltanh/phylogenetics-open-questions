module

public import OccurrenceSketch.Defs

public section

namespace OccurrenceSketch

open scoped BigOperators

theorem occurrence_distance (a b cap : ℕ) (ha : a ≤ cap) (hb : b ≤ cap) :
    (∑ j ∈ Finset.range cap, (occurrence a j - occurrence b j) ^ 2) = (gapCount a b : ℤ) := by
  sorry

theorem network_multiset_distance {C : Type} [Fintype C] (a b cap : C → ℕ)
    (ha : ∀ c, a c ≤ cap c) (hb : ∀ c, b c ≤ cap c) :
    (∑ c, ∑ j ∈ Finset.range (cap c), (occurrence (a c) j - occurrence (b c) j) ^ 2) =
      ∑ c, (gapCount (a c) (b c) : ℤ) := by
  sorry

theorem simultaneous_failure_count {P Ω : Type} [DecidableEq Ω]
    (pairs : Finset P) (bad : P → Finset Ω) (budget : ℕ)
    (h : (∑ p ∈ pairs, (bad p).card) ≤ budget) :
    (pairs.biUnion bad).card ≤ budget := by
  sorry

end OccurrenceSketch
