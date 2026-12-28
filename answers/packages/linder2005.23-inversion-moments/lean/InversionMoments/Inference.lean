module

public import InversionMoments.Gauge
public import InversionMoments.Path

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


theorem estimate_from_readings (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (floor : ℝ) (hc : 0 < floor)
    (hFloor : floor ≤ Real.exp (-2 * pathHeight eta))
    (X Y : Order n) (anchor : Fin n) (s t : ℕ) (revX revY : Bool)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b < Real.exp (-2 * pathHeight eta))
    (hAvg : (∑ k ∈ Finset.range n,
      ‖moment k X Y - (expectedMoment (angle n k) eta : ℂ)‖) ≤ n*a)
    (hZero : ‖moment 0 X Y - (expectedMoment (angle n 0) eta : ℂ)‖ ≤ b) :
    let W := fun k => -Real.log (max floor
      (magnitude anchor k (reading s revX X) (reading t revY Y)))
    (∀ j : Fin L, |max 0 (classEstimate n L W j) - eta j| ≤ (2*a+b/2)/floor) ∧
    |max 0 (totalEstimate n L W) - exposure eta| ≤ (2*a+b/2)/floor := by
  have p := orientation_good n anchor X Y _
    (hZero.trans_lt (hb.trans_le (moment_min hEta _)))
  have e : (fun k => -Real.log (max floor
      (magnitude anchor k (reading s revX X) (reading t revY Y)))) =
      (fun k => clippedLog floor (moment k X Y)) := by
    funext k
    rw [p.2]; rfl
  dsimp only
  rw [e]
  exact projection_error n L hn eta hEta floor hc hFloor _ a b ha hAvg hZero

end InversionMoments
