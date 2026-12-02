import EskinNoisyPPH.Defs

open EskinNoisyPPH
open scoped BigOperators

namespace EskinNoisyPPHChallenge

variable {n m : ℕ}

theorem tree_iff_pair_tests (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔ allPairTests fixed h := by
  sorry

theorem formula_iff_feasible (fixed : Option (Hap m)) (data : Input n m) (h : Phase n m) :
    (∃ z p, cellClauses data h z ∧ selectorClauses fixed h p ∧
      violatedCost data z = totalCost data h) ↔
    admitsTree fixed h ∧ totalCost data h ≠ ⊤ := by
  sorry

theorem stopped_relaxation_is_optimal (fixed : Option (Hap m)) (data : Input n m)
    (active : Finset (Fin m × Fin m)) (h : Phase n m)
    (feasible : allPairTests fixed h)
    (optimal : ∀ other, relaxedTests fixed other active → totalCost data h ≤ totalCost data other) :
    admitsTree fixed h ∧ ∀ other, admitsTree fixed other → totalCost data h ≤ totalCost data other := by
  sorry

theorem event_tree_normal_form (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔
      ∃ (t : EventTree m) (r : Hap m) (placement : Fin n → Bool → Fin (m + 1)),
        allowsRoot fixed r ∧ ∀ i copy, h i copy = eventLabel t r (placement i copy) := by
  sorry

theorem fixed_tree_minimum (data : Input n m) (t : EventTree m) (r : Hap m) :
    treeScore data t r =
      ∑ i, (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).inf
        (fun place => placementCost (data i) t r place.1 place.2) := by
  sorry

theorem copying_first_never_increases_cost (observed : Fin n → Hap m) (h : Phase n m) :
    totalCost (homozygousCosts observed) (firstCopies h) ≤
      totalCost (homozygousCosts observed) h := by
  sorry

theorem rooted_homozygous_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) ↔
    (∃ corrected : Fin n → Hap m, admitsTree (some (zeroAnc m)) (doubleCopies corrected) ∧
      totalCost (homozygousCosts observed) (doubleCopies corrected) ≤ (K : Cost)) := by
  sorry

theorem free_ancestry_anchor_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree none h ∧
      totalCost (homozygousCosts (anchored observed K)) h ≤ (K : Cost)) ↔
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) := by
  sorry

end EskinNoisyPPHChallenge
