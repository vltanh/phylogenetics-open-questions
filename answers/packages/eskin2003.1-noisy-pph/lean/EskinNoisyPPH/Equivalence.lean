module

public import EskinNoisyPPH.Construct

public section

namespace EskinNoisyPPH

variable {n m : ℕ}

/-- The pair criterion is necessary and sufficient for a perfect-phylogeny witness. -/
theorem tree_iff_pair_tests (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔ allPairTests fixed h := by
  refine ⟨tree_implies_pair_tests fixed h, ?_⟩
  intro ht
  obtain ⟨t, r, placement, hr, hs⟩ := (event_tree_iff_pair_tests fixed h).mp ht
  have he : h = fun i copy => eventLabel t r (placement i copy) := funext fun i => funext (hs i)
  rw [he]
  exact event_placement_admits_tree fixed t r placement hr

/-- The weighted clause formula decodes exactly the feasible phases at their prescribed cell costs. -/
theorem formula_iff_feasible (fixed : Option (Hap m)) (data : Input n m) (h : Phase n m) :
    (∃ z p, cellClauses data h z ∧ selectorClauses fixed h p ∧
      violatedCost data z = totalCost data h) ↔
    admitsTree fixed h ∧ totalCost data h ≠ ⊤ := by
  rw [tree_iff_pair_tests]
  exact formula_iff_finite_pair_tests fixed data h

/-- A relaxed optimum passing every pair test realizes the minimum cost over compatible phases. -/
theorem stopped_relaxation_is_optimal (fixed : Option (Hap m)) (data : Input n m)
    (active : Finset (Fin m × Fin m)) (h : Phase n m)
    (feasible : allPairTests fixed h)
    (optimal : ∀ other, relaxedTests fixed other active → totalCost data h ≤ totalCost data other) :
    admitsTree fixed h ∧ ∀ other, admitsTree fixed other → totalCost data h ≤ totalCost data other := by
  have hs := stopped_relaxation_pair_optimal fixed data active h feasible optimal
  exact ⟨(tree_iff_pair_tests fixed h).mpr hs.1,
    fun other ht => hs.2 other ((tree_iff_pair_tests fixed other).mp ht)⟩

/-- Compatibility always has a witness with one event vertex for every binary site. -/
theorem event_tree_normal_form (fixed : Option (Hap m)) (h : Phase n m) :
    admitsTree fixed h ↔
      ∃ (t : EventTree m) (r : Hap m) (placement : Fin n → Bool → Fin (m + 1)),
        allowsRoot fixed r ∧ ∀ i copy, h i copy = eventLabel t r (placement i copy) := by
  exact (tree_iff_pair_tests fixed h).trans (event_tree_iff_pair_tests fixed h)

end EskinNoisyPPH
