import SpeciesRemovalKernel.Main

namespace SpeciesRemovalKernel

theorem reduction_language (x : FormulaInput) :
    SATLanguage x ↔ RemovalLanguage (reduce x) := by
  constructor
  · intro hs
    exact ⟨unique_species, support_species, support_gene x.2,
      (reduction_correct x.2).mp hs⟩
  · intro hr
    exact (reduction_correct x.2).mpr hr.2.2.2

theorem reduction_parameter (x : FormulaInput) :
    combinedParameter (reduce x) = 4 * x.1 + 6 := by
  change x.1 + Fintype.card (Taxon x.1) = 4 * x.1 + 6
  have hcount : Fintype.card (Taxon x.1) = 3 * x.1 + 6 := taxon_count
  rw [hcount]
  omega

/-- Any compression of removal instances transfers, with an explicit polynomial
length bound, to CNF satisfiability parameterized by its number of variables. -/
theorem compression_pullback
    (satTime : (FormulaInput → List Bool) → Prop)
    (removalTime : (RemovalInput → List Bool) → Prop)
    (hcompose : ∀ f, removalTime f → satTime (f ∘ reduce))
    (hc : HasPolyCompression RemovalLanguage combinedParameter removalTime) :
    HasPolyCompression SATLanguage (fun x => x.1) satTime := by
  rcases hc with ⟨f,A,C,d,hf,hcorrect,hsize⟩
  refine ⟨f ∘ reduce,A,C * 7^d,d,hcompose f hf,?_,?_⟩
  · intro x
    exact (reduction_language x).trans (hcorrect (reduce x))
  · intro x
    have hp : combinedParameter (reduce x) + 1 ≤ 7 * (x.1 + 1) := by
      rw [reduction_parameter]
      omega
    calc
      ((f ∘ reduce) x).length ≤ C * (combinedParameter (reduce x) + 1)^d := hsize _
      _ ≤ C * (7 * (x.1 + 1))^d := by gcongr
      _ = (C * 7^d) * (x.1 + 1)^d := by rw [mul_pow]; ring

/-- The SAT lower-bound hypothesis is exactly the credited external theorem.
No complexity collapse or polynomial-time assertion is installed as an axiom. -/
theorem no_polynomial_compression
    (satTime : (FormulaInput → List Bool) → Prop)
    (removalTime : (RemovalInput → List Bool) → Prop)
    (hcompose : ∀ f, removalTime f → satTime (f ∘ reduce))
    (hSAT : ¬ HasPolyCompression SATLanguage (fun x => x.1) satTime) :
    ¬ HasPolyCompression RemovalLanguage combinedParameter removalTime := by
  intro hc
  exact hSAT (compression_pullback satTime removalTime hcompose hc)

end SpeciesRemovalKernel
