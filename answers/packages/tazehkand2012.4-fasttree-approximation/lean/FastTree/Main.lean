import FastTree.Reflective

namespace FastTree

theorem input_distinct (n : ℕ) (x y z : Taxon n) (h : input n x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  rcases x with _ | (i | d) <;> rcases y with _ | (j | e) <;>
    rcases z with _ | (k | f) <;> simp only [input] at h
  all_goals first | contradiction | skip
  · simp
  · simp
  · refine ⟨?_, ?_, ?_⟩
    · simpa using h.2.2
    · simpa using ne_of_gt h.1
    · simpa using ne_of_gt h.2.1

theorem taxon_count (n : ℕ) : Fintype.card (Taxon n) = 3*n+1 := by
  simp [Taxon]
  omega

theorem goodLevel_injective (n : ℕ) : Function.Injective (@goodLevel n) := by
  intro x y h
  rcases x with _ | (i | d) <;> rcases y with _ | (j | e)
  · rfl
  · have := j.isLt
    simp only [goodLevel] at h
    omega
  · simp only [goodLevel] at h
    omega
  · have := i.isLt
    simp only [goodLevel] at h
    omega
  · have hi := i.isLt
    have hj := j.isLt
    simp only [goodLevel] at h
    exact congrArg main (Fin.ext (by omega))
  · simp only [goodLevel] at h
    omega
  · simp only [goodLevel] at h
    omega
  · simp only [goodLevel] at h
    omega
  · simp only [goodLevel] at h
    exact congrArg witness (Fin.ext (by omega))

/-- The claimed alphabet equals the leaf union; no unused padding taxa occur. -/
theorem leaf_union (n : ℕ) (hn : 3 ≤ n) (v : Taxon n) :
    ∃ x y z, input n x y z ∧ (v = x ∨ v = y ∨ v = z) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let d₀ : Fin (2*n) := ⟨0, by omega⟩
  rcases v with _ | (i | d)
  · refine ⟨anchor n, main i₀, witness d₀, ?_, Or.inl rfl⟩
    change 0 < 2*n-0
    omega
  · refine ⟨anchor n, main i, witness d₀, ?_, Or.inr (Or.inl rfl)⟩
    change 0 < 2*n-i.val
    have := i.isLt
    omega
  · refine ⟨anchor n, main i₀, witness d, ?_, Or.inr (Or.inr rfl)⟩
    change d.val < 2*n-0
    simpa using d.isLt

/-- Exact optimum, achieved by the explicit caterpillar hierarchy. -/
theorem compatible_optimum (n : ℕ) :
    IsTree (goodTree n) ∧ familyScore (goodTree n) = inputCount n ∧
      ∀ H : Hierarchy (Taxon n), familyScore H ≤ familyScore (goodTree n) := by
  refine ⟨goodTree_isTree n, good_score n, ?_⟩
  intro H
  rw [good_score]
  exact family_score_upper H

/-- Full quantified counterexample, including existence of legal runs and the
actual output scores for every sorted order. -/
theorem unbounded_approximation (k : ℕ) :
    ∃ n ≥ 3,
      (∃ r : Ranking (Taxon n), Sorted (closeness (input n)) r) ∧
      IsTree (goodTree n) ∧
      ∀ r : Ranking (Taxon n), Sorted (closeness (input n)) r →
        (k+1)*familyScore (output r) < familyScore (goodTree n) := by
  obtain ⟨n, hn, hbad⟩ := no_constant_factor k
  refine ⟨n, hn, family_rankings_exist n, goodTree_isTree n, ?_⟩
  intro r hs
  rw [fasttree_score r hs, good_score]
  exact hbad

theorem exact_reflective_runs {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (H : Hierarchy V) (hH : Reflective H) :
    (∃ r : Ranking V, Sorted (closeness (reflected H)) r) ∧
    ∀ r : Ranking V, Sorted (closeness (reflected H)) r →
      ∀ x y z, reflected (output r) x y z ↔ reflected H x y z := by
  refine ⟨sorted_exists (closeness (reflected H))
    (closeness_symm (reflected H) (reflected_symm H)), ?_⟩
  intro r hs x y z
  exact reflective_exact hH r hs x y z

end FastTree
