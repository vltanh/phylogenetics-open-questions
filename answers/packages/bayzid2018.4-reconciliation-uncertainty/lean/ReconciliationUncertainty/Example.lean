module

public import ReconciliationUncertainty.Defs

@[expose] public noncomputable section

namespace ReconciliationUncertainty
open ReconciliationUncertainty.Tree

private def score (a b : Tree (Fin 6)) := directCost host (lift₂ a b) false 1 1

private lemma cellValue (a b : Tree (Fin 6)) (n : ℕ)
    (h : ((localSplits (lift₂ a b)).map fun p =>
      (if localDup host p.1 p.2 then 1 else 0) + localLoss host p.1 p.2).sum = n) :
    score a b = n := by
  rw [← h]
  simp [score, directCost, Function.comp_def]

private lemma cell00 : score a₀ b₀ = 0 := by
  simpa using cellValue a₀ b₀ 0 (by decide +kernel)
private lemma cell01 : score a₀ b₁ = 4 := by
  simpa using cellValue a₀ b₁ 4 (by decide +kernel)
private lemma cell10 : score a₁ b₀ = 4 := by
  simpa using cellValue a₁ b₀ 4 (by decide +kernel)
private lemma cell11 : score a₁ b₁ = 8 := by
  simpa using cellValue a₁ b₁ 8 (by decide +kernel)

private lemma grid_masses (A B : Finset (Fin 6)) :
    splitMass correlated A B = splitMass anticorrelated A B ∧
    splitMass correlated A B = splitMass independent A B := by
  have e : support a₁ = support a₀ := by decide
  have f : support b₁ = support b₀ := by decide
  simp only [splitMass, avg, correlated, anticorrelated, independent, lift₂, localSplits,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e, f, List.filter_append,
    List.length_append, Nat.cast_add]
  constructor <;> ring

theorem cost_variance_example :
    (∀ A B, splitMass correlated A B = splitMass anticorrelated A B ∧
      splitMass correlated A B = splitMass independent A B) ∧
    avg correlated (fun G => directCost host G false 1 1) = 4 ∧
    avg anticorrelated (fun G => directCost host G false 1 1) = 4 ∧
    avg independent (fun G => directCost host G false 1 1) = 4 ∧
    variance correlated = 16 ∧ variance anticorrelated = 0 ∧ variance independent = 8 := by
  refine ⟨grid_masses, ?_⟩
  have h0 := cell00
  have h1 := cell01
  have h2 := cell10
  have h3 := cell11
  unfold score at h0 h1 h2 h3
  norm_num [variance, avg, correlated, anticorrelated, independent, h0, h1, h2, h3]

end ReconciliationUncertainty
