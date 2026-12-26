import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace PursuitJet

noncomputable def rapid (r : ℝ) : ℝ :=
  1 / 2 * Real.log ((1 + r) / (1 - r))

noncomputable def normal (r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - r ^ 2)

noncomputable def coefficient (r : ℝ) : ℝ := (1 - r ^ 2) / (1 + r ^ 2)

noncomputable def pursuit (r s : ℝ) : ℝ :=
  coefficient r * (rapid s - rapid r + r * (normal s - normal r))

noncomputable def field (t r s : ℝ) : ℝ := pursuit r s / (1 - t)

noncomputable def velocity (b : ℝ) : ℝ := rapid b

noncomputable def acceleration (b : ℝ) : ℝ :=
  normal b * rapid b - (rapid b + b * normal b) / (1 + b ^ 2)

noncomputable def ratio (b : ℝ) : ℝ := acceleration b / velocity b

noncomputable def wedge (b c : ℝ) : ℝ :=
  velocity b * acceleration c - velocity c * acceleration b

noncomputable def metricCoefficient (r : ℝ) : ℝ :=
  (1 + r ^ 2) / (1 - r ^ 2) ^ 2

noncomputable def christoffel (r : ℝ) : ℝ :=
  r * (3 + r ^ 2) / ((1 - r ^ 2) * (1 + r ^ 2))

noncomputable def covariantAcceleration (r v a : ℝ) : ℝ :=
  a + christoffel r * v ^ 2

def CollinearJet (v₁ v₂ a₁ a₂ : ℝ) : Prop :=
  ∃ k : ℝ, a₁ = k * v₁ ∧ a₂ = k * v₂

end PursuitJet
-- END SHARED DEFINITIONS

namespace PursuitJetChallenge
open PursuitJet

theorem rapid_ge {b : ℝ} (hb : 0 ≤ b) (hb1 : b < 1) : b ≤ rapid b := by
  sorry

theorem normal_bounds {b : ℝ} (hb : 0 ≤ b) (hb4 : b ≤ 1 / 4) :
    0 ≤ normal b ∧ normal b ≤ b ^ 2 := by
  sorry

theorem ratio_bounds {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 4) :
    b ^ 2 / 2 < 1 + ratio b ∧ 1 + ratio b < 2 * b ^ 2 := by
  sorry

theorem ratio_strict {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ratio t < ratio (2 * t) := by
  sorry

theorem wedge_pos {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    0 < wedge t (2 * t) := by
  sorry

theorem not_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (acceleration t) (acceleration (2 * t)) := by
  sorry

theorem not_covariant_collinear {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8) :
    ¬ CollinearJet (velocity t) (velocity (2 * t))
      (covariantAcceleration 0 (velocity t) (acceleration t))
      (covariantAcceleration 0 (velocity (2 * t)) (acceleration (2 * t))) := by
  sorry

theorem clock_wedge_pos {t s q : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8)
    (hs : 0 < s) :
    0 < (s * velocity t) * (s ^ 2 * acceleration (2 * t) + q * velocity (2 * t)) -
      (s * velocity (2 * t)) * (s ^ 2 * acceleration t + q * velocity t) := by
  sorry

theorem hasDerivAt_rapid {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt rapid (1 / (1 - b ^ 2)) b := by
  sorry

theorem hasDerivAt_normal {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt normal (b / (1 - b ^ 2)) b := by
  sorry

theorem hasDerivAt_metricCoefficient_zero : HasDerivAt metricCoefficient 0 0 := by
  sorry

theorem field_hasDerivAt {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1)
    {x y : ℝ → ℝ} (hx0 : x 0 = 0) (hy0 : y 0 = b)
    (hx : HasDerivAt x (rapid b) 0)
    (hy : HasDerivAt y (pursuit b 0) 0) :
    HasDerivAt (fun t => field t (x t) (y t)) (acceleration b) 0 := by
  sorry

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
  sorry

theorem one_step_error {X : Type*} [MetricSpace X]
    (Φ : X → X) (x y xnext ynext : X) {q δ₁ δ₂ : ℝ}
    (happrox : dist xnext (Φ x) ≤ δ₁)
    (hstable : dist (Φ x) (Φ y) ≤ q * dist x y)
    (href : dist (Φ y) ynext ≤ δ₂) :
    dist xnext ynext ≤ q * dist x y + (δ₁ + δ₂) := by
  sorry

theorem finite_error_bound {e : ℕ → ℝ} {q δ : ℝ} {m : ℕ}
    (hq : 1 ≤ q) (hδ : 0 ≤ δ) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ q * e j + δ) :
    e m ≤ (m : ℝ) * δ * q ^ m := by
  sorry

theorem mesh_error_bound {e : ℕ → ℝ} {L D h T : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hm : (m : ℝ) * h ≤ T) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ (1 + L * h) * e j + D * h ^ 2) :
    e m ≤ D * h * T * Real.exp (L * T) := by
  sorry

end PursuitJetChallenge
