import BurstPipes.Main

namespace BurstPipesChallenge

open BurstPipes Filter

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem pipe_observations_tv_sq (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (n ell : ℕ)
    (u v : Law (Word A n)) :
    tv (pipeObservation π retention hRetention hRetention' n ell u) (pipeObservation π retention hRetention hRetention' n ell v) ^ 2 ≤
      4 * n * stationaryCost π * retention ^ (2 * ell) := by
  exact BurstPipes.pipe_observations_tv_sq π hπ hRetention hRetention' n ell u v

theorem phase_level_bound (s h t : ℕ) (ht : t ≤ 4 * h) :
    2 ^ phaseDepth s t ≤ 16 ^ phaseExponent s h t := by
  exact BurstPipes.phase_level_bound s h t ht

theorem endpoint_level_identity (j : ℕ) : pipeCount j = 2 ^ endDepth j := by
  exact BurstPipes.endpoint_level_identity j

theorem budget_step (j : ℕ) : budget (j + 1) = budget j * ratio ^ burst j := by
  exact BurstPipes.budget_step j

theorem stage_tv_bound (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta) (j : ℕ)
    (u v : Law (Word A (pipeCount j))) :
    tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) u)
      (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) v) ^ 2 ≤
        4 * stationaryCost π * budget j := by
  exact BurstPipes.stage_tv_bound π hπ hRetention hRetention' hRetentionθ j u v

theorem stage_tv_tendsto_zero (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (hRetentionθ : retention ≤ theta)
    (u v : (j : ℕ) → Law (Word A (pipeCount j))) :
    Tendsto (fun j =>
      tv (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (u j))
        (pipeObservation π retention hRetention hRetention' (pipeCount j) (pipeLength j) (v j)))
      atTop (nhds 0) := by
  exact BurstPipes.stage_tv_tendsto_zero π hπ hRetention hRetention' hRetentionθ u v

end BurstPipesChallenge
