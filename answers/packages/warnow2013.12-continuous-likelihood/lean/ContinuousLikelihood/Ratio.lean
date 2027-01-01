module

public import ContinuousLikelihood.Frequencies
public import ContinuousLikelihood.Inequalities

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- A single residual bound controls every likelihood far from the reference law. -/
theorem residual_ratio {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q z : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (hpos : ∀ y, 0 < q y)
    (hk : 0 < k) (x : Fin k → Ω) :
    likelihood z x ≤ Real.exp (2 * residual q x / k - k * tv q z ^ 2 / 2) * likelihood q x := by
  sorry

end ContinuousLikelihood
