module

public import CriticalCensus.Monotonicity
public import CriticalCensus.Classification

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

open Filter Topology

theorem census_solvable_iff {q : ℕ} {M : Channel (q+1)} (hM : Stochastic M) (b : ℕ) :
    (∃ (i j : Fin (q+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ)) ↔ ¬ Forgets b M Set.univ := by
  sorry

theorem census_nonreconstruction {d b : ℕ} {M : Channel (d+1)}
    (hd : 0 < d) (hb : 2 ≤ b) (hM : Stochastic M) (hi : IrreducibleChannel M)
    (hs : Below b M) :
    ¬ ∃ (i j : Fin (d+1)) (ℓ : ℝ), 0 < ℓ ∧
      Tendsto (fun n : ℕ => distance b M n i j) atTop (𝓝 ℓ) := by
  sorry

end CriticalCensus
