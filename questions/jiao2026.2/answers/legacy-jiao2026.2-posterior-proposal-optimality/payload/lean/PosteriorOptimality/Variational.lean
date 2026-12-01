module

public import PosteriorOptimality.Defs

@[expose] public section

namespace PosteriorOptimality

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

theorem energy_sub (E : Energy V) (u v : V) :
    E.form (u - v) (u - v) = E.form u u - 2 * E.form v u + E.form v v := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [E.symm u v]
  ring

/-- Completing the square proves the variational upper bound at a Poisson solution. -/
theorem score_gap (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) :
    f u - score E f v = E.form (v - u) (v - u) := by
  rw [energy_sub, hu v, hu u]
  unfold score
  ring

theorem score_le_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) (v : V) : score E f v ≤ f u := by
  have h := E.nonneg (v - u)
  rw [← score_gap E f u hu v] at h
  linarith

theorem score_at_poisson (E : Energy V) (f : V →ₗ[ℝ] ℝ) (u : V)
    (hu : Poisson E f u) : score E f u = f u := by
  unfold score
  rw [hu u]
  ring

/-- Test-function restriction: every ideal score is bounded by a lifted fine score. -/
theorem score_lift_le (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u) (u : W) :
    score coarse h u ≤ score fine f (J u) := by
  unfold score
  rw [pairing u]
  linarith [domination u]

/-- This statement also compares extended suprema when either is infinite. -/
theorem upper_bound_transfer (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ u, fine.form (J u) (J u) ≤ coarse.form u u)
    (B : ℝ) (bound : ∀ v, score fine f v ≤ B) :
    ∀ u, score coarse h u ≤ B := by
  intro u
  exact le_trans (score_lift_le fine coarse f h J pairing domination u) (bound (J u))

/-- An explicit lower bound on the variance gap, requiring only two Poisson equations. -/
theorem variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    2 * (coarse.form v v - fine.form (J v) (J v)) ≤
      varianceValue f u stationaryVariance - varianceValue h v stationaryVariance := by
  have hs := score_le_poisson fine f u hu (J v)
  unfold score at hs
  rw [pairing v] at hs
  have hp := hv v
  unfold varianceValue
  linarith

theorem posterior_variance_optimality (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ u, f (J u) = h u)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue h v stationaryVariance ≤ varianceValue f u stationaryVariance := by
  have hg := variance_gap fine coarse f h J pairing u v hu hv stationaryVariance
  linarith [domination v]

/-- Exact decomposition into a flow-capacity defect and a nonnegative memory defect. -/
theorem exact_variance_gap (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance - varianceValue h v stationaryVariance =
      2 * (coarse.form v v - fine.form (J v) (J v)) +
      2 * fine.form (J v - u) (J v - u) := by
  have hs := score_gap fine f u hu (J v)
  unfold score at hs
  rw [pairing v] at hs
  have hp := hv v
  unfold varianceValue
  linarith

/-- Equality for one statistic is exactly zero capacity defect and zero energy residual. -/
theorem variance_equality_iff (fine : Energy V) (coarse : Energy W)
    (f : V →ₗ[ℝ] ℝ) (h : W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] V)
    (pairing : ∀ v, f (J v) = h v)
    (domination : ∀ v, fine.form (J v) (J v) ≤ coarse.form v v)
    (u : V) (v : W) (hu : Poisson fine f u) (hv : Poisson coarse h v)
    (stationaryVariance : ℝ) :
    varianceValue f u stationaryVariance = varianceValue h v stationaryVariance ↔
      coarse.form v v = fine.form (J v) (J v) ∧
      fine.form (J v - u) (J v - u) = 0 := by
  have he := exact_variance_gap fine coarse f h J pairing u v hu hv stationaryVariance
  have hd := domination v
  have hn := fine.nonneg (J v - u)
  constructor
  · intro hvv
    constructor <;> linarith
  · rintro ⟨hc, hm⟩
    linarith

end PosteriorOptimality
