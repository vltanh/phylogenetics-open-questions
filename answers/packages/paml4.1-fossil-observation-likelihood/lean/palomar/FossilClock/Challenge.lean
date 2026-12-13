import FossilClock.Model

noncomputable section

open FossilClock
open scoped BigOperators

namespace FossilClockChallenge

theorem interval_mass_difference (rate t low high : ℝ)
    (hwidth : low < high) (hfound : low < t) :
    oldestMass rate t low high =
      Real.exp (-(rate * max (t - high) 0)) - Real.exp (-(rate * (t - low))) := by
  sorry

theorem log_likelihood_concave {k : ℕ} (s : Fin k → Survey)
    (hv : ∀ i, (s i).Valid) :
    ConcaveOn ℝ {scale | 0 ≤ scale ∧ 0 < likelihood s scale}
      (fun scale => Real.log (likelihood s scale)) := by
  sorry

theorem unique_fossil_mle {k : ℕ} (s : Fin k → Survey)
    (hv : ∀ i, (s i).Valid) (hfound : ∃ i, (s i).hasFind) :
    ∃! r : ℝ, 0 ≤ r ∧ ∀ x : ℝ, 0 ≤ x → likelihood s x ≤ likelihood s r := by
  sorry

theorem survey_deficit_le_wait (s : Survey) (scale wait : ℝ)
    (hpos : 0 ≤ wait) (hrate : 0 ≤ s.rate) (hfound : Compatible s scale wait) :
    deficit s scale ≤ s.rate * wait := by
  sorry

theorem accepted_by_wait_bound {k : ℕ} (s : Fin k → Survey) (wait : Fin k → ℝ)
    (scale cutoff : ℝ) (hv : ∀ i, (s i).Valid) (hscale : 0 ≤ scale)
    (hpos : ∀ i, 0 ≤ wait i) (hfound : ∀ i, Compatible (s i) scale (wait i))
    (hbound : (∑ i, (s i).rate * wait i) ≤ cutoff) :
    Accepted s scale cutoff := by
  sorry

theorem upper_spline_endpoint {k : ℕ} (s : Fin k → Survey) (cutoff : ℝ)
    (hk : 0 < k) (hv : ∀ i, (s i).Valid) (hc : 0 < cutoff) :
    ∃! r : ℝ, 0 ≤ r ∧ deficitSum s r = cutoff := by
  sorry

theorem strict_clock_scale_profile (L : ℝ → ℝ) (r : ℝ) (hr : 0 < r) :
    Set.range (fun m : Set.Ioi (0 : ℝ) => L ((m : ℝ) * r)) =
      Set.range (fun q : Set.Ioi (0 : ℝ) => L (q : ℝ)) := by
  sorry

theorem conditioning_sign_changes :
    let s₁ : Survey := ⟨1, 1, 1, .oldestCell 1 (1001/1000)⟩
    let s₂ : Survey := ⟨1, 0, 3/100, .oldestCell (98/100) 2⟩
    let d := fun x => boundaryScore s₁ x + 2 * boundaryScore s₂ x
    0 < d (2001/2000) ∧ d (1001/1000) < 0 ∧ 0 < d (11/10) ∧ d (9/5) < 0 := by
  sorry

end FossilClockChallenge
