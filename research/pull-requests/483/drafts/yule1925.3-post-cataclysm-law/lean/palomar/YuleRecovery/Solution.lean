import YuleRecovery.Main

noncomputable section
namespace YuleRecoveryChallenge
open YuleRecovery

theorem recovery_formula (F : ℝ → ℝ) (p g s t z : ℝ)
    (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t z =
      Real.exp (-(g * t)) *
        (F (1 - p + p * kernel s t z) - F (1 - p)) / (1 - F (1 - p)) +
        cohort g s t z := by
  exact YuleRecovery.recovery_formula F p g s t z hS

theorem cohort_one (g s t : ℝ) :
    cohort g s t 1 = 1 - Real.exp (-(g * t)) := by
  exact YuleRecovery.cohort_one g s t

theorem recover_endpoints (F : ℝ → ℝ) (p g s t : ℝ)
    (hF : F 1 = 1) (hS : 1 - F (1 - p) ≠ 0) :
    recover F p g s t 0 = 0 ∧ recover F p g s t 1 = 1 := by
  exact YuleRecovery.recover_endpoints F p g s t hF hS

theorem geom_thinning (x p z : ℝ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    shock p (geom x) z = (p * (1 + x) / (1 + p * x)) * geom (p * x) z := by
  exact YuleRecovery.geom_thinning x p z hx hp hp1 hz hz1

theorem geom_growth (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    geom x (geom y z) = geom (x + y + x * y) z := by
  exact YuleRecovery.geom_growth x y z hx hy hz hz1

theorem shocks_compose (F : ℝ → ℝ) (p r z : ℝ) :
    shock r (shock p F) z = shock (p * r) F z := by
  exact YuleRecovery.shocks_compose F p r z

theorem mixture_bound (a u v j : ℝ) (ha : 0 ≤ a)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    |(a * u + j) - (a * v + j)| ≤ a := by
  exact YuleRecovery.mixture_bound a u v j ha hu hu1 hv hv1

end YuleRecoveryChallenge
