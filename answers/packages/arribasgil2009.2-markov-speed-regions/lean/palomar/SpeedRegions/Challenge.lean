import SpeedRegions.Defs

set_option autoImplicit false

namespace SpeedRegionsChallenge

open SpeedRegions

theorem compressed_grid {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (x : Coord) :
    likelihood p v emit true x = likelihood p v emit false x := by
  sorry

theorem visits_unique {k : ℕ} (p : Parameters k) (valid : p.Valid) :
    ∃! v : State k → ℝ, Visits p v := by
  sorry

theorem stationary_region {k : ℕ} (p : Parameters k) (valid : p.Valid)
    (v : State k → ℝ) (visits : Visits p v) :
    (∀ i, ∑ a, v (i, a) * p.boundary i a 0 = 1) ∧
    (∑ s, stationary p v s) = 1 ∧
    (∀ t, ∑ s, stationary p v s * transition p s t = stationary p v t) := by
  sorry

theorem hidden_state_bound {k d : ℕ} (sequence : ℕ → ℝ)
    (nonsingular : (Hankel k sequence).det ≠ 0)
    (rho prob : Fin d → ℝ) (outer : Matrix (Fin d) (Fin d) ℝ)
    (realizes : ∀ n, sequence n = successMoment rho prob outer n) : k ≤ d := by
  sorry

theorem resolvent_moment {k : ℕ} (rho probability : Fin k → ℝ) (eta : ℝ) (n : ℕ) :
    successMoment rho probability (redraw rho eta) n =
      transformedMoment rho probability eta n + eta *
        ∑ j ∈ Finset.range n, successMoment rho probability (redraw rho eta) j *
          transformedMoment rho probability eta (n - 1 - j) := by
  sorry

theorem transformed_rank {k : ℕ} (rho probability : Fin k → ℝ) (eta : ℝ)
    (weights : Weights rho) (speeds : Speeds probability) (he : eta < 1) :
    0 < (Hankel k (transformedMoment rho probability eta)).det := by
  sorry

end SpeedRegionsChallenge
