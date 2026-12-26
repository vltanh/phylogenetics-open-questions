import BurstPipes.Channels
import BurstPipes.Geometry

namespace BurstPipes

open Filter

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Theorem 3.3(a): the stage bound, for completely arbitrary laws of the pipe heads.
In the broadcast application these are the head laws conditional on two root states. -/
theorem stage_tv_bound (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta) (j : ℕ)
    (u v : Law (Word A (pipeCount j))) :
    tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) u)
      (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) v) ^ 2 ≤
        4 * stationaryCost π * budget j := by
  have h := pipe_observations_tv_sq π hπ hRetention hRetention'
    (pipeCount j) (pipeLength j) u v
  have he : 2 * pipeLength j = 6 * burst j := by simp [pipeLength]; omega
  have hp : retention ^ (2 * pipeLength j) ≤ theta ^ (2 * pipeLength j) :=
    pow_le_pow_left₀ hRetention hRetentionθ _
  have hc : 0 ≤ 4 * (pipeCount j : ℝ) * stationaryCost π :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (stationaryCost_nonneg π)
  have ht := h.trans (mul_le_mul_of_nonneg_left hp hc)
  simpa only [he, pipeCount, Nat.cast_pow, Nat.cast_ofNat, budget,
    mul_assoc, mul_comm, mul_left_comm] using ht

/-- Theorem 3.3(b): total variation vanishes, without an entropy-envelope hypothesis. -/
theorem stage_tv_tendsto_zero (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta)
    (u v : (j : ℕ) → Law (Word A (pipeCount j))) :
    Tendsto (fun j =>
      tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (u j))
        (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (v j)))
      atTop (nhds 0) := by
  let d : ℕ → ℝ := fun j =>
    tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (u j))
      (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (v j))
  have hbound : ∀ j, d j ^ 2 ≤ 4 * stationaryCost π * budget j := by
    intro j
    exact stage_tv_bound π hπ hRetention hRetention' hRetentionθ j (u j) (v j)
  have hupper : Tendsto (fun j => 4 * stationaryCost π * budget j) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul budget_tendsto_zero
  have hsq : Tendsto (fun j => d j ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun j => sq_nonneg (d j)) hbound hupper
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hd : ∀ j, 0 ≤ d j := fun j => tv_nonneg _ _
  change Tendsto (fun j => Real.sqrt (d j ^ 2)) atTop (nhds (Real.sqrt 0)) at hsqrt
  have hf : (fun j => Real.sqrt (d j ^ 2)) = d := by
    funext j
    exact Real.sqrt_sq (hd j)
  rwa [hf, Real.sqrt_zero] at hsqrt

end BurstPipes
