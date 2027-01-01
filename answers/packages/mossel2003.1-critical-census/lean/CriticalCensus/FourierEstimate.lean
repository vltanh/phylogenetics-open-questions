module

public import CriticalCensus.Product
public import CriticalCensus.ReplaceFactors
public import CriticalCensus.ReplaceTypes
public import CriticalCensus.GaussianRate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem fourier_estimate {d : ℕ} {L : Frame d} {a c A : ℝ}
    {Q : Fin (d+1) → Block d} (ha : 0 < a)
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℝ, 0 < s → ∀ xs : Level (d+1), (xs.length:ℝ) = s^2 →
      ∀ t, inDomain (s*a) t →
      ‖(xs.map (fun i => phi L a (Q i) (s⁻¹ • t))).prod -
        (Real.exp (-mixedRate L a Q π t) : ℂ)‖ ≤
        D * (1/s + imbalance π s xs) * envelope c t := by
  sorry

end CriticalCensus
