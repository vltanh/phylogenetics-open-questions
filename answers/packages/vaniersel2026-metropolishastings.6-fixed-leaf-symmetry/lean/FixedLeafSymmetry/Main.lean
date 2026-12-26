import FixedLeafSymmetry.Defs

open scoped BigOperators

namespace FixedLeafSymmetry

variable {V : Type*} {A B : Type*}

/-- Acting freely on the incoming orders gives an order dividing 2^r. -/
theorem parent_order_divisibility (G X : Type*) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (r : ℕ) (horders : Fintype.card X = 2 ^ r)
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Fintype.card G ∣ 2 ^ r := by
  sorry

/-- The port-pairing bound on the weight gives an unweighted count bound. -/
theorem port_pairing_count [Fintype V] (n r : ℕ) (autOrder : V → ℕ)
    (hgroups : ∀ v, 0 < autOrder v ∧ autOrder v ≤ 2 ^ r)
    (hlabelled : weightSum autOrder * (2 : ℚ) ^ (treeCount n r + r) *
      ((treeCount n r).factorial : ℚ) * (r.factorial : ℚ) ≤ (arcCount n r).factorial) :
    Fintype.card V * 2 ^ treeCount n r * (treeCount n r).factorial * r.factorial ≤
      (arcCount n r).factorial := by
  sorry

/-- Recovering the cross-arc permutation proves the factorial lower bound. -/
theorem permutation_family_count (A : Type*) [Fintype A] (k : ℕ)
    (twoChains : Equiv.Perm (Fin k) → A) (recover : Function.Injective twoChains) :
    k.factorial ≤ Fintype.card A := by
  sorry

theorem gadget_multiplicity_count (m c : ℕ) (hm : 0 < m) :
    (arcMultiplicities m c).card = (m + c - 1).choose c := by
  sorry

/-- Distinct base networks and arc multiplicities have distinct expansions. -/
theorem gadget_family_count (A B : Type*) [Fintype A] [Fintype B]
    (m c : ℕ) (hm : 0 < m)
    (insert : A × {x // x ∈ arcMultiplicities m c} → B)
    (recover : Function.Injective insert) :
    Fintype.card B ≥ (m + c - 1).choose c * Fintype.card A := by
  sorry

/-- Count marked vertical insertions by the base and resulting network. -/
theorem weighted_growth_step [Fintype A] [Fintype B] (n r : ℕ)
    (autA marksA : A → ℕ) (autB marksB : B → ℕ)
    (hposA : ∀ a, 0 < autA a) (hposB : ∀ b, 0 < autB b)
    (hinput : ∀ a, (arcCount n r).choose 2 ≤ marksA a)
    (houtput : ∀ b, marksB b ≤ 2 * (r + 1))
    (hmarks : markedWeightSum autA marksA = markedWeightSum autB marksB) :
    (((arcCount n r).choose 2 : ℕ) : ℚ) * weightSum autA ≤
      2 * ((r + 1 : ℕ) : ℚ) * weightSum autB := by
  sorry

/-- Normalized marked weight under the reciprocal-automorphism law. -/
theorem contractible_gadget_weight (Wsmall Wlarge Wmarked : ℚ) (m g : ℕ)
    (hWlarge : 0 < Wlarge) (hg : 0 < g)
    (hmark : (g : ℚ) * Wmarked = (m : ℚ) * Wsmall) :
    Wmarked / Wlarge = (m : ℚ) * Wsmall / ((g : ℚ) * Wlarge) := by
  sorry

end FixedLeafSymmetry
