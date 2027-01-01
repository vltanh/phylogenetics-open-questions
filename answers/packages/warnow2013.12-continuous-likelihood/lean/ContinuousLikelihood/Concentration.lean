module

public import ContinuousLikelihood.Frequencies

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Markov's inequality for the sum of the scaled squared frequency errors. -/
theorem residual_mass {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q : Law Ω)
    (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y) (hk : 0 < k) :
    1 / 2 ≤ independentMass (k := k) q
      {x | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)} := by
  sorry

end ContinuousLikelihood
