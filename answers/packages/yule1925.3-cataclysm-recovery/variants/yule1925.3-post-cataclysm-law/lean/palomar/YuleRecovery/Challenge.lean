import Mathlib

-- Shared definitions, verbatim from Defs.lean.
noncomputable section
open MeasureTheory
namespace YuleRecovery

-- x is the nonnegative geometric mean minus one.
def geom (x z : ℝ) : ℝ := z / (1 + x * (1 - z))
def affine (p z : ℝ) : ℝ := 1 - p + p * z
def shock (p : ℝ) (F : ℝ → ℝ) (z : ℝ) : ℝ :=
  F (affine p z) - F (1 - p)
def kernel (s t z : ℝ) : ℝ := geom (Real.exp (s * t) - 1) z
def cohort (g s t z : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..t, g * Real.exp (-(g * a)) * kernel s a z
def original (g s T z : ℝ) : ℝ :=
  Real.exp (-(g * T)) * kernel s T z + cohort g s T z
def raw (F : ℝ → ℝ) (p g s t z : ℝ) : ℝ :=
  shock p F (kernel s t z) +
    (1 - F (1 - p)) * Real.exp (g * t) * cohort g s t z
def recover (F : ℝ → ℝ) (p g s t z : ℝ) : ℝ :=
  raw F p g s t z / ((1 - F (1 - p)) * Real.exp (g * t))

end YuleRecovery

namespace YuleRecoveryChallenge
open YuleRecovery

theorem recovery_formula (F : ℝ → ℝ) (p g s t z : ℝ)
    (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t z =
      Real.exp (-(g * t)) *
        (F (1 - p + p * kernel s t z) - F (1 - p)) / (1 - F (1 - p)) +
        cohort g s t z := by
  sorry

theorem cohort_one (g s t : ℝ) :
    cohort g s t 1 = 1 - Real.exp (-(g * t)) := by
  sorry

theorem recover_endpoints (F : ℝ → ℝ) (p g s t : ℝ)
    (hF : F 1 = 1) (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t 0 = 0 ∧ recover F p g s t 1 = 1 := by
  sorry

theorem geom_thinning (x p z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    shock p (geom x) z = (p * (1 + x) / (1 + p * x)) * geom (p * x) z := by
  sorry

theorem geom_growth (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x + y + x * y) z := by
  sorry

theorem shocks_compose (F : ℝ → ℝ) (p r z : ℝ) :
    shock r (shock p F) z = shock (p * r) F z := by
  sorry

theorem mixture_bound (a u v j : ℝ) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |(a * u + j) - (a * v + j)| ≤ a := by
  sorry

end YuleRecoveryChallenge
