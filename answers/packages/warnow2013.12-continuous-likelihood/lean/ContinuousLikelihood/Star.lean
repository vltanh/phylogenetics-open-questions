module

public import ContinuousLikelihood.Concentration
public import ContinuousLikelihood.Ratio
public import ContinuousLikelihood.Change

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Bounded log-likelihood slack cannot protect the smaller model under local separation. -/
theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  sorry

end ContinuousLikelihood
