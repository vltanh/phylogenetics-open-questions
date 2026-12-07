module

public import EskinNoisyPPH.Defs

public section

open scoped BigOperators

namespace EskinNoisyPPH

variable {n m : ℕ}

private theorem finite_cost_iff (data : Input n m) (h : Phase n m) :
    totalCost data h ≠ ⊤ ↔ ∀ i j, data i j (call (h i false j) (h i true j)) ≠ ⊤ := by
  simp only [totalCost, WithTop.sum_ne_top, Finset.mem_univ, true_implies]

private theorem cell_charge (data : Input n m) (h : Phase n m) (z : CallBits n m)
    (hz : cellClauses data h z) : violatedCost data z = totalCost data h := by
  classical
  unfold violatedCost totalCost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [hz.1]
  simp [Finset.sum_ite_eq']

private theorem selector_iff (fixed : Option (Hap m)) (h : Phase n m) :
    (∃ p, selectorClauses fixed h p) ↔ allPairTests fixed h := by
  constructor
  · rintro ⟨p, hsome, hselected⟩ j k hjk
    obtain ⟨a, ha, hp⟩ := hsome j k hjk
    exact ⟨a, ha, hselected j k a hjk ha hp⟩
  · intro hp
    classical
    refine ⟨fun j k a => decide (¬ occurs h j k a), ?_, ?_⟩
    · intro j k hjk
      obtain ⟨a, ha, hn⟩ := hp j k hjk
      exact ⟨a, ha, decide_eq_true hn⟩
    · intro j k a _ _ ha
      exact of_decide_eq_true ha

/-- The call and selector clauses preserve finite cost and the complete pair compatibility tests. -/
theorem formula_iff_finite_pair_tests (fixed : Option (Hap m)) (data : Input n m)
    (h : Phase n m) :
    (∃ z p, cellClauses data h z ∧ selectorClauses fixed h p ∧
      violatedCost data z = totalCost data h) ↔
    allPairTests fixed h ∧ totalCost data h ≠ ⊤ := by
  constructor
  · rintro ⟨z, p, hz, hp, _⟩
    exact ⟨(selector_iff fixed h).mp ⟨p, hp⟩, (finite_cost_iff data h).mpr fun i j =>
      hz.2 i j _ ((hz.1 i j _).mpr rfl)⟩
  · rintro ⟨ht, hc⟩
    classical
    let z : CallBits n m := fun i j d => decide (d = call (h i false j) (h i true j))
    have hz : cellClauses data h z := by
      constructor
      · intro i j d
        simp [z]
      · intro i j d hd
        have he : d = call (h i false j) (h i true j) := by simpa [z] using hd
        rw [he]
        exact (finite_cost_iff data h).mp hc i j
    obtain ⟨p, hp⟩ := (selector_iff fixed h).mpr ht
    exact ⟨z, p, hz, hp, cell_charge data h z hz⟩

/-- A compatible relaxed optimum minimizes the cost over all phases passing the pair tests. -/
theorem stopped_relaxation_pair_optimal (fixed : Option (Hap m)) (data : Input n m)
    (active : Finset (Fin m × Fin m)) (h : Phase n m)
    (feasible : allPairTests fixed h)
    (optimal : ∀ other, relaxedTests fixed other active → totalCost data h ≤ totalCost data other) :
    allPairTests fixed h ∧
      ∀ other, allPairTests fixed other → totalCost data h ≤ totalCost data other :=
  ⟨feasible, fun other compatible => optimal other fun j k hjk _ => compatible j k hjk⟩

/-- If an observed row provides the root, free and specified pair tests coincide. -/
theorem observed_root_pair_tests (h : Phase n m) (i : Fin n) (copy : Bool) :
    allPairTests none h ↔ allPairTests (some (h i copy)) h := by
  constructor
  · intro ht j k hjk
    obtain ⟨a, _, ha⟩ := ht j k hjk
    refine ⟨a, ?_, ha⟩
    intro r hr he
    have hr' := Option.some.inj hr
    subst r
    exact ha ⟨i, copy, he.symm⟩
  · intro ht j k hjk
    obtain ⟨a, _, ha⟩ := ht j k hjk
    exact ⟨a, by simp [allowedOmission], ha⟩

end EskinNoisyPPH
