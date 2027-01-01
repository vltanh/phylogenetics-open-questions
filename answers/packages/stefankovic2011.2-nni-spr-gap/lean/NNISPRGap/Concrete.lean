module

public import NNISPRGap.Example
public import NNISPRGap.Polynomial
public import NNISPRGap.MainResult

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem five_taxa :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G ∧
    ∀ L : ℝ, 1000000 ≤ L →
      (∀ μ : Row → Measure (Branch → ℝ), (∀ x, prior (μ x)) →
        ∀ᶠ N : ℕ in Filter.atTop, failure G L μ N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) ∧
      (∀ N : ℕ, 100000000000*(5:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L) →
        failure G L (fun _ => uniformJC Branch) N ≤
          Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*5))) := by
  sorry


end NNISPRGap
