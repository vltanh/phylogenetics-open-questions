import CladeClosure.Sharp

namespace CladeClosure

variable {I X : Type*} [Fintype I] [Nonempty I] [Fintype X] [DecidableEq X]

/-- Number of array-entry evaluations in the three scans in Algorithm 1:
the internal pairs in every input, every output coordinate, and the cross pairs.
The algorithm may omit diagonal output entries; counting them is an upper bound. -/
theorem canonical_scan_bound (C : Finset X) :
    Fintype.card I * (internalPairs C).card +
        Fintype.card I * (Fintype.card X)^2 + (crossPairs C).card ≤
      (2 * Fintype.card I + 1) * (Fintype.card X)^2 := by
  have hi : (internalPairs C).card ≤ (Fintype.card X)^2 := by
    have hs : internalPairs C ⊆ (Finset.univ : Finset X).product Finset.univ := by
      intro p _
      simp
    simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, pow_two]
      using Finset.card_le_card hs
  have hc : (crossPairs C).card ≤ (Fintype.card X)^2 := by
    have hs : crossPairs C ⊆ (Finset.univ : Finset X).product Finset.univ := by
      intro p _
      simp
    simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, pow_two]
      using Finset.card_le_card hs
  have hmul := Nat.mul_le_mul_left (Fintype.card I) hi
  nlinarith

end CladeClosure
