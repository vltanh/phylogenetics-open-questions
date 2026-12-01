import SpeciesRemovalKernel.Defs
namespace SpeciesRemovalKernelChallenge
open SpeciesRemovalKernel

section Target0
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem variable_forces (i : Fin n) (D : Finset (Taxon n)) (hd : D.card ≤ n)
    (hm : MD (species n) (keep (variableBlock i) (survivors D))) :
    pos i ∈ D ∨ neg i ∈ D := by
  sorry

end Target0

section Target1
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem clause_test (C : Finset (Literal n)) (K : Finset (Taxon n))
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    MD (species n) (keep (clauseBlock C) K) ↔ (clauseTaxa C ∩ K).Nonempty := by
  sorry

end Target1

section Target2
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem gene_assignment_iff (F : Formula n) (σ : Fin n → Bool) :
    MD (species n) (keep (gene F) (survivors (deletions σ))) ↔ Satisfies F σ := by
  sorry

end Target2

section Target3
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem feasible_iff (F : Formula n) (D : Finset (Taxon n)) :
    Feasible F D ↔ D = deletions (decode D) ∧ Satisfies F (decode D) := by
  sorry

end Target3

section Target4
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem exact_bijection (F : Formula n) :
    Nonempty ({σ : Fin n → Bool // Satisfies F σ} ≃
      {D : Finset (Taxon n) // Feasible F D}) := by
  sorry

end Target4

section Target5
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem exact_repair_count (F : Formula n) :
    Nat.card {σ : Fin n → Bool // Satisfies F σ} =
      Nat.card {D : Finset (Taxon n) // Feasible F D} := by
  sorry

end Target5

section Target6
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem ordinary_tree_reduction (F : Formula n) :
    (∃ σ, Satisfies F σ) ↔
      ∃ D : Finset (Taxon n), D.card ≤ n ∧
        MD (tidy (species n)) (tidy (keep (gene F) (survivors D))) := by
  sorry

end Target6

section Target7
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem no_polynomial_compression
    (satTime : (FormulaInput → List Bool) → Prop)
    (removalTime : (RemovalInput → List Bool) → Prop)
    (hcompose : ∀ f, removalTime f → satTime (f ∘ reduce))
    (hSAT : ¬ HasPolyCompression SATLanguage (fun x => x.1) satTime) :
    ¬ HasPolyCompression RemovalLanguage combinedParameter removalTime := by
  sorry

end Target7

section Target8
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem taxon_count : Fintype.card (Taxon n) = 3 * n + 6 := by
  sorry

end Target8

section Target9
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem reduction_parameter (x : FormulaInput) :
    combinedParameter (reduce x) = 4 * x.1 + 6 := by
  sorry

end Target9

section Target10
variable {n : ℕ}
open SpeciesRemovalKernel.Tree

theorem ordinary_species_valid : Unique (tidy (species n)) ∧
    NoUnary (tidy (species n)) ∧ support (tidy (species n)) = Finset.univ := by
  sorry

end Target10

end SpeciesRemovalKernelChallenge
