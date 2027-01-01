module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem replace_types {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    {π : Vec (d+1)} (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1)
    {s : ℝ} (hs : 0 < s) {xs : Level (d+1)} (hlen : (xs.length:ℝ) = s^2)
    (t : Vec d) (hw : inDomain a (s⁻¹ • t)) :
    ‖(Real.exp (-listRate L a Q xs (s⁻¹ • t)) : ℂ) -
      (Real.exp (-mixedRate L a Q π t) : ℂ)‖ ≤
      A * imbalance π s xs * ‖t‖^2 * Real.exp (-(c * ‖t‖^2)) := by
  sorry

end CriticalCensus
