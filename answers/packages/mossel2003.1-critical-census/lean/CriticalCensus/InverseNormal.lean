module

public import CriticalCensus.Characteristic
public import CriticalCensus.DualFrame
public import CriticalCensus.GaussianRate

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem inverse_normal {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {Q : Fin (d+1) → Block d} (hd : 0 < d)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hm : momentsMatch F b H π A V)
    (hQ : ∀ i, describes (Q i) F h [i]) (L : Frame d) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Vec d,
      let w := fun t => (Real.exp (-mixedRate L (scale b h) Q π t) : ℂ) *
        wave (-dotProduct t (L z))
      Integrable w ∧ (∫ t, w t) = ((K * density (V h) z : ℝ) : ℂ) := by
  sorry

end CriticalCensus
