import SaturationRadius.Defs

set_option autoImplicit false

namespace SaturationRadiusChallenge

open SaturationRadius

/-- Theorem 1, separation in fidelity units, including closed-pendant rivals. -/
theorem quartet_separation (m E : ℝ) (hm : 0 < m) (hE : 1 < E)
    (s t : Split) (hst : s ≠ t) (r u : PairFidelity)
    (hr : ClosedPendantModel m E s r) (hu : ClosedPendantModel m E t u) :
    m*(E-1) ≤ ‖r-u‖ := by
  sorry

/-- Theorem 1, a positive symmetric quartet pair at equality. -/
theorem separation_is_sharp (m E : ℝ) (hm : 0 < m) (hE : 1 < E) (hcap : m*E < 1)
    (s t : Split) (hst : s ≠ t) :
    Model m E s (symmetricPairs m E s) ∧ Model m E t (symmetricPairs m E t) ∧
    ‖symmetricPairs m E s - symmetricPairs m E t‖ = m*(E-1) := by
  sorry

/-- Interval feasibility cannot contain different splits below the minimax radius. -/
theorem unique_feasible_quartet (m E eps : ℝ) (hm : 0 < m) (hE : 1 < E)
    (he : 2*eps < m*(E-1)) (obs r u : PairFidelity) (s t : Split)
    (hr : ClosedPendantModel m E s r) (hu : ClosedPendantModel m E t u)
    (hb : ‖r-obs‖ ≤ eps) (hb' : ‖u-obs‖ ≤ eps) : s = t := by
  sorry

/-- Theorem 2, both validity and sharpness of the clipped log-four-point rule. -/
theorem exact_clipped_radius (m E cubic : ℝ) (hm : 0 < m) (hE : 1 < E)
    (hcap : m*E < 1) (hc : CubicRoot E cubic) :
    0 < clippedRadius m E cubic ∧ clippedRadius m E cubic < m*(E-1)/2 ∧
    (∀ (s : Split) (r obs : PairFidelity), Model m E s r →
       ‖obs-r‖ < clippedRadius m E cubic → Chooses m obs s) ∧
    (∀ eps > clippedRadius m E cubic, ∃ (s : Split) (r obs : PairFidelity),
       Model m E s r ∧ ‖obs-r‖ < eps ∧ ∃ t, t ≠ s ∧
       splitProduct s (clipped m obs) < splitProduct t (clipped m obs)) := by
  sorry

/-- Full-site lower bound for the saturated CFN symmetric quartet pair. -/
theorem symmetric_binary_sample_lower (m E : ℝ) (hm : 0 < m) (hE : 1 < E)
    (hsat : m*E ≤ 1/16) (n : ℕ)
    (test : (Fin n → Fin 4 → Bool) → ℝ)
    (hvalid : ∀ sample, 0 ≤ test sample ∧ test sample ≤ 1)
    (herror : testingError
      (cfnLaw (symmetricPairs m E .ab_cd) ((m*E)^2))
      (cfnLaw (symmetricPairs m E .ac_bd) ((m*E)^2)) test ≤ 1/2) :
    1/(16*(m*(E-1))^2) ≤ (n : ℝ) := by
  sorry

end SaturationRadiusChallenge
