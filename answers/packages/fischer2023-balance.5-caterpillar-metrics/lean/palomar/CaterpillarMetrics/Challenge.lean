module
public import CaterpillarMetrics.Defs
public noncomputable section

namespace CaterpillarMetricsChallenge
open CaterpillarMetrics
open scoped BigOperators

theorem rootRankIdentity (t : Tree) (ht : binary t) :
    Nat.dist (rank t) (rank (cat (leaves t))) = rank (cat (leaves t)) - rank t := by
  sorry

theorem absolute_cherry_bound (t : Tree) (ht : binary t) (hn : 2 ≤ leaves t) :
    lOne t ≤ 2*(leaves t-2) := by
  sorry

theorem tiedEight :
    ∃ t, binary t ∧ leaves t=8 ∧ code t ≠ code (perfect 3) ∧
      lOne t = lOne (perfect 3) ∧
      ∀ u, binary u → leaves u=8 → lOne u ≤ lOne t := by
  sorry

theorem multiplicityBound (t : Tree) (ht : binary t) : 3*sq t+1 ≤ (leaves t)^2 := by
  sorry

theorem histogram_cross_bound (a b : Tree) (ha : binary a) (hb : binary b) :
    3 * (∑ r ∈ (internalLabels a).toFinset ∪ (internalLabels b).toFinset,
      occ a r * occ b r) + 1 ≤ leaves a * leaves b := by
  sorry

theorem perfect_multiplicity (h : ℕ) : 3*sq (perfect h)+1 = (leaves (perfect h))^2 := by
  sorry

theorem binary_height_capacity (t : Tree) (ht : binary t) :
    leaves t ≤ 2^height t ∧ (leaves t = 2^height t ↔ t = perfect (height t)) := by
  sorry

theorem rootSuppression :
    code (perfect 2) ≠ code (cat 4) ∧
      ∃ xs ∈ orders 4, sides (proper (perfect 2)) 4 = sides (catClusters xs) 4 := by
  sorry

theorem mixed_agreement_bound (word : List Bool) :
    mixedAgreement word ≤ min (word.count true) (word.count false) *
      (max (word.count true) (word.count false)).choose 2 := by
  sorry

theorem mixed_agreement_attained (a b : ℕ) :
    mixedAgreement (List.replicate b false ++ List.replicate a true) = b * a.choose 2 := by
  sorry

theorem binary_split_half {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    2*(a*b.choose 2) ≤ a*b.choose 2+b*a.choose 2 ∧
    (2*(a*b.choose 2) = a*b.choose 2+b*a.choose 2 ↔ a=b) := by
  sorry

theorem binary_local_triplets (t : Tree) (ht : binary t) :
    2*localTriplets t ≤ (leaves t).choose 3 ∧
      (2*localTriplets t = (leaves t).choose 3 ↔ ∃ h, t = perfect h) := by
  sorry

end CaterpillarMetricsChallenge
