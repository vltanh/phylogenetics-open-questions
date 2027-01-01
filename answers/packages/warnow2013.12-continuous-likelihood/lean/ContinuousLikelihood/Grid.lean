module

public import ContinuousLikelihood.Model
public import ContinuousLikelihood.Inequalities

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Independent rows followed by a fixed observation map define a probability law. -/
theorem output_probability {Ω : Type} [Fintype Ω] [DecidableEq Ω] {j r : ℕ}
    (d : Draws j r → Ω) (u : Rows j r) (hu : stochastic u) :
    ProbabilityLaw (output d u) := by
  sorry

/-- Rounding the rows gives a finite cover by laws with the same observation maps. -/
theorem grid_envelope {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι] {j r : ℕ}
    (d : ι → Draws j r → Ω) (bad : ι → Prop) (m : ℕ) (hm : 0 < m) :
    ∃ G : Finset (Law Ω), (∀ q ∈ G, q ∈ family d bad) ∧
      G.card ≤ budget (Fintype.card ι) j r m ∧ Envelope (scale j r m) (family d bad) G := by
  sorry

end ContinuousLikelihood
