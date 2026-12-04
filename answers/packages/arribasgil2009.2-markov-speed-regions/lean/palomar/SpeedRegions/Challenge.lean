import SpeedRegions.Defs

open scoped BigOperators Matrix

namespace SpeedRegions

/-- Theorem 1, expected visits before leaving a region. -/
theorem visits_unique {k : ℕ} (p : Parameters k) (valid : p.Valid) :
    ∃! v : State k → ℝ, Visits p v := by
  sorry

/-- Theorem 1, renewal flow at region exits and at a stationary emitted column. -/
theorem stationary_region {k : ℕ} (p : Parameters k) (valid : p.Valid)
    (v : State k → ℝ) (visits : Visits p v) :
    (∀ i, ∑ a, v (i, a) * p.boundary i a 0 = 1) ∧
    (∑ s, stationary p v s) = 1 ∧
    (∀ t, ∑ s, stationary p v s * transition p s t = stationary p v t) := by
  sorry

/-- Section 2, the separated boundary recurrence computes the exact dense likelihood. -/
theorem compressed_grid {k : ℕ} (p : Parameters k) (v : State k → ℝ)
    (emit : Grid k) (x : Coord) :
    likelihood p v emit true x = likelihood p v emit false x := by
  sorry

/-- Theorem 2, strict Hankel rank of distinguishable region speeds. -/
theorem distinct_speed_rank {k : ℕ} (hk : 0 < k) (rho probability : Fin k → ℝ)
    (weights : Weights rho) (speeds : Speeds probability) (eta : ℝ) (he : 0 < eta ∧ eta < 1) :
    0 < (Hankel k (successMoment rho probability (redraw rho eta))).det := by
  sorry

/-- Theorem 2, no lower-dimensional hidden chain can produce those success probabilities. -/
theorem minimum_speed_states {k d : ℕ} (hk : 0 < k) (rho probability : Fin k → ℝ)
    (weights : Weights rho) (speeds : Speeds probability) (eta : ℝ) (he : 0 < eta ∧ eta < 1)
    (otherRho otherProbability : Fin d → ℝ) (otherOuter : Matrix (Fin d) (Fin d) ℝ)
    (equal : ∀ n, successMoment rho probability (redraw rho eta) n =
      successMoment otherRho otherProbability otherOuter n) : k ≤ d := by
  sorry

/-- Theorem 2, coefficient form of the rank-one resolvent. -/
theorem resolvent_moment {k : ℕ} (rho probability : Fin k → ℝ) (eta : ℝ) (n : ℕ) :
    successMoment rho probability (redraw rho eta) n =
      transformedMoment rho probability eta n + eta *
        ∑ j ∈ Finset.range n, successMoment rho probability (redraw rho eta) j *
          transformedMoment rho probability eta (n - 1 - j) := by
  sorry

/-- Theorem 2, finite observations recover the speeds and weights up to relabelling. -/
theorem recover_speeds {k : ℕ} (hk : 0 < k) (rho p sigma q : Fin k → ℝ)
    (weights₁ : Weights rho) (weights₂ : Weights sigma) (speeds₁ : Speeds p) (speeds₂ : Speeds q)
    (eta : ℝ) (he : 0 < eta ∧ eta < 1)
    (equal : ∀ n < 2 * k,
      successMoment rho p (redraw rho eta) n = successMoment sigma q (redraw sigma eta) n) :
    ∃ reindex : Equiv.Perm (Fin k), ∀ i, p i = q (reindex i) ∧ rho i = sigma (reindex i) := by
  sorry

end SpeedRegions
