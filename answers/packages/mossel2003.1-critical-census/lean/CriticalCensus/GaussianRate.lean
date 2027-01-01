module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem rate_lower {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (ha : 0 < a) (hQ : controlled L a Q c A) {π : Vec (d+1)}
    (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) (t : Vec d) :
    c * ‖t‖^2 ≤ mixedRate L a Q π t := by
  sorry

theorem rate_identity {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {Q : Fin (d+1) → Block d} (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hm : momentsMatch F b H π A V) (hQ : ∀ i, describes (Q i) F h [i])
    (L : Frame d) (t : Vec d) :
    mixedRate L (scale b h) Q π t =
      form (V h) ((2 * Real.pi) • (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec t) / 2 := by
  sorry

end CriticalCensus
