module

public import ContinuousLikelihood.Frequencies

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- A second moment transfers a positive probability from a local alternative. -/
theorem transfer_event {Ω : Type} [Fintype Ω] {k : ℕ} (p q : Law Ω)
    (hp : ∀ y, 0 < p y) (C : ℝ) (hk : 0 < k)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (E : Set (Fin k → Ω)) (he : 1 / 2 ≤ independentMass q E) :
    Real.exp (-C) / 4 ≤ independentMass p E := by
  sorry

end ContinuousLikelihood
