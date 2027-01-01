module

public import CriticalCensus.Extinction
public import CriticalCensus.Transfer

@[expose] public noncomputable section

namespace CriticalCensus

theorem census_criterion {q : ℕ} {b : ℕ} {M : Channel q} {R : Set (Fin q)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hne : R.Nonempty) (hR : Closed M R)
    (hF : Forgets b M R) :
    Forgets b M Set.univ ↔ ¬ Expanding b M R := by
  rw [census_reduction hM hne hR hF, extinction_criterion hb hM hR]

theorem critical_erasure {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) * ((1 / Real.sqrt b)^2) = 1 ∧
    Stochastic (erasure (1 / Real.sqrt b)) ∧
    ¬ Forgets b (erasure (1 / Real.sqrt b)) Set.univ := by
  sorry

end CriticalCensus
