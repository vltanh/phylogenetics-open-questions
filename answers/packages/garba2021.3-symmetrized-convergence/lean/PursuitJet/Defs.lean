import Mathlib

/-! Definitions for the local obstruction in the explicit two-pair pursuit field.
The original finite projection algorithm is not redefined as this differential system.
-/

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
