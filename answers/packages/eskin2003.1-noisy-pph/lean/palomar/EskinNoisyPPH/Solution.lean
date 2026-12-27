module

public import EskinNoisyPPH.Main

public section

open scoped BigOperators
open EskinNoisyPPH

namespace EskinNoisyPPHChallenge

variable {n m : ℕ}

theorem tree_iff_pair_tests (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔ allPairTests fixed h := by
  exact EskinNoisyPPH.tree_iff_pair_tests fixed h

theorem formula_iff_feasible (fixed : Option (Hap m)) (data : Input n m) (h : Phase n m) :
    (∃ z p, cellClauses data h z ∧ selectorClauses fixed h p ∧
      violatedCost data z = totalCost data h) ↔
    admitsTree fixed h ∧ totalCost data h ≠ ⊤ := by
  exact EskinNoisyPPH.formula_iff_feasible fixed data h

theorem stopped_relaxation_is_optimal (fixed : Option (Hap m)) (data : Input n m)
    (active : Finset (Fin m × Fin m)) (h : Phase n m)
    (feasible : allPairTests fixed h)
    (optimal : ∀ other, relaxedTests fixed other active → totalCost data h ≤ totalCost data other) :
    admitsTree fixed h ∧ ∀ other, admitsTree fixed other → totalCost data h ≤ totalCost data other := by
  exact EskinNoisyPPH.stopped_relaxation_is_optimal fixed data active h feasible optimal

theorem event_tree_normal_form (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔
      ∃ (t : EventTree m) (r : Hap m) (placement : Fin n → Bool → Fin (m + 1)),
        allowsRoot fixed r ∧ ∀ i copy, h i copy = eventLabel t r (placement i copy) := by
  exact EskinNoisyPPH.event_tree_normal_form fixed h

theorem copying_first_never_increases_cost (observed : Fin n → Hap m) (h : Phase n m) :
    totalCost (homozygousCosts observed) (firstCopies h) ≤
      totalCost (homozygousCosts observed) h := by
  exact EskinNoisyPPH.copying_first_never_increases_cost observed h

theorem placement_cost_by_counts (data : Calls m) (t : EventTree m) (r : Hap m)
    (u v : Fin (m + 1)) :
    letI := Classical.propDecidable
    placementCost data t r u v =
      ∑ j, costOnEdge data r j ((if below t u j then 1 else 0) + (if below t v j then 1 else 0)) := by
  exact EskinNoisyPPH.placement_cost_by_counts data t r u v

theorem rooted_homozygous_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) ↔
    (∃ corrected : Fin n → Hap m, admitsTree (some (zeroAnc m)) (doubleCopies corrected) ∧
      totalCost (homozygousCosts observed) (doubleCopies corrected) ≤ (K : Cost)) := by
  exact EskinNoisyPPH.rooted_homozygous_reduction observed K

theorem free_ancestry_anchor_reduction (observed : Fin n → Hap m) (K : ℕ) :
    (∃ h, admitsTree none h ∧
      totalCost (homozygousCosts (anchored observed K)) h ≤ (K : Cost)) ↔
    (∃ h, admitsTree (some (zeroAnc m)) h ∧
      totalCost (homozygousCosts observed) h ≤ (K : Cost)) := by
  exact EskinNoisyPPH.free_ancestry_anchor_reduction observed K

end EskinNoisyPPHChallenge
