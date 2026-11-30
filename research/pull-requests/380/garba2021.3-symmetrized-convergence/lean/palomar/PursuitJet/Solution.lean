import PursuitJet.Main

namespace PursuitJetChallenge
open PursuitJet

theorem rapid_ge {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) : b ≤ rapid b := by
  exact PursuitJet.rapid_ge hb hb1

theorem normal_bounds {b : ℝ} (hb : 0 ≤ b) (hb4 : b ≤ 1 / 4) :
    0 ≤ normal b ∧ normal b ≤ b ^ 2 := by
  exact PursuitJet.normal_bounds hb hb4

theorem ratio_bounds {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 4) :
    b ^ 2 / 2 < 1 + ratio b ∧ 1 + ratio b < 2 * b ^ 2 := by
  exact PursuitJet.ratio_bounds hb hb4

theorem ratio_strict {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ratio t < ratio (2 * t) := by
  exact PursuitJet.ratio_strict ht ht8

theorem wedge_pos {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    0 < wedge t (2 * t) := by
  exact PursuitJet.wedge_pos ht ht8

theorem not_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (acceleration t) (acceleration (2 * t)) := by
  exact PursuitJet.not_collinear ht ht8

theorem not_covariant_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (covariantAcceleration 0 (velocity t) (acceleration t))
      (covariantAcceleration 0 (velocity (2 * t)) (acceleration (2 * t))) := by
  exact PursuitJet.not_covariant_collinear ht ht8

theorem clock_wedge_pos {t s q : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8)
    (hs : 0 < s) :
    0 < (s * velocity t) * (s ^ 2 * acceleration (2 * t) + q * velocity (2 * t)) -
      (s * velocity (2 * t)) * (s ^ 2 * acceleration t + q * velocity t) := by
  exact PursuitJet.clock_wedge_pos ht ht8 hs

theorem hasDerivAt_rapid {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt rapid (1 / (1 - b ^ 2)) b := by
  exact PursuitJet.hasDerivAt_rapid hb0 hb1

theorem hasDerivAt_normal {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt normal (b / (1 - b ^ 2)) b := by
  exact PursuitJet.hasDerivAt_normal hb0 hb1

theorem hasDerivAt_metricCoefficient_zero : HasDerivAt metricCoefficient 0 0 := by
  exact PursuitJet.hasDerivAt_metricCoefficient_zero

theorem field_hasDerivAt {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1)
    {x y : ℝ → ℝ} (hx0 : x 0 = 0) (hy0 : y 0 = b)
    (hx : HasDerivAt x (rapid b) 0)
    (hy : HasDerivAt y (pursuit b 0) 0) :
    HasDerivAt (fun t => field t (x t) (y t)) (acceleration b) 0 := by
  exact PursuitJet.field_hasDerivAt hb0 hb1 hx0 hy0 hx hy

theorem derivative_wedge_pos {b : ℝ} (hb : 0 < b) (hb8 : b ≤ 1 / 8)
    {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hx₁0 : x₁ 0 = 0) (hy₁0 : y₁ 0 = b)
    (hx₂0 : x₂ 0 = 0) (hy₂0 : y₂ 0 = 2 * b)
    (hx₁ : HasDerivAt x₁ (rapid b) 0)
    (hy₁ : HasDerivAt y₁ (pursuit b 0) 0)
    (hx₂ : HasDerivAt x₂ (rapid (2 * b)) 0)
    (hy₂ : HasDerivAt y₂ (pursuit (2 * b) 0) 0) :
    0 < rapid b * deriv (fun t => field t (x₂ t) (y₂ t)) 0 -
      rapid (2 * b) * deriv (fun t => field t (x₁ t) (y₁ t)) 0 := by
  exact PursuitJet.derivative_wedge_pos hb hb8 hx₁0 hy₁0 hx₂0 hy₂0 hx₁ hy₁ hx₂ hy₂

theorem one_step_error {X : Type*} [MetricSpace X]
    (Φ : X → X) (x y xnext ynext : X) {q δ₁ δ₂ : ℝ}
    (happrox : dist xnext (Φ x) ≤ δ₁)
    (hstable : dist (Φ x) (Φ y) ≤ q * dist x y)
    (href : dist (Φ y) ynext ≤ δ₂) :
    dist xnext ynext ≤ q * dist x y + (δ₁ + δ₂) := by
  exact PursuitJet.one_step_error Φ x y xnext ynext happrox hstable href

theorem finite_error_bound {e : ℕ → ℝ} {q δ : ℝ} {m : ℕ}
    (hq : 1 ≤ q) (hδ : 0 ≤ δ) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ q * e j + δ) :
    e m ≤ (m : ℝ) * δ * q ^ m := by
  exact PursuitJet.finite_error_bound hq hδ h0 hstep

theorem mesh_error_bound {e : ℕ → ℝ} {L D h T : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hm : (m : ℝ) * h ≤ T) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ (1 + L * h) * e j + D * h ^ 2) :
    e m ≤ D * h * T * Real.exp (L * T) := by
  exact PursuitJet.mesh_error_bound hL hD hh hT hm h0 hstep

end PursuitJetChallenge
