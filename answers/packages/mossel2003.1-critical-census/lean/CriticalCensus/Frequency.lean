module

public import CriticalCensus.CellPhase

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

def normalWave {d : ℕ} (L : Frame d) (a : ℝ) (Q : Fin (d+1) → Block d)
    (π : Vec (d+1)) (v t : Vec d) : ℂ :=
  (Real.exp (-mixedRate L a Q π t) : ℂ) * wave (-dotProduct t (L v))

theorem compare_frequency {d : ℕ} {L : Frame d} {a c A : ℝ}
    {Q : Fin (d+1) → Block d} (ha : 0 < a)
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 0 < s → ∀ xs : Level (d+1), (xs.length:ℝ) = s^2 →
      ∀ x y z : Vec d, (s*a) • (z-y) ∈ shape L → ∀ t,
        ‖(window d (s*a)).indicator (blockWave L a s Q xs (y-x)) t -
          normalWave L a Q π (z-x) t‖ ≤
          D * (1/s + imbalance π s xs) * envelope c t := by
  sorry

end CriticalCensus
