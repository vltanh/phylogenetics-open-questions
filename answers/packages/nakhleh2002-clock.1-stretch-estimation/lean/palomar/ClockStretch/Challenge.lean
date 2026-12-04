import ClockStretch.Defs

open Filter ClockStretch
open scoped BigOperators

namespace ClockStretchChallenge

theorem stretch_stability {I : Type*} [Fintype I] [Nonempty I]
    (accepted : Set (I → ℝ)) (h : accepted.Nonempty) (x y : I → ℝ) :
    |logStretch accepted x - logStretch accepted y| ≤ maxLogError x y := by
  sorry

theorem signal_to_log_budget (g : ℝ → ℝ)
    (strict : StrictMonoOn g (Set.Ioi 0)) (x y eps : ℝ)
    (x_pos : 0 < x) (y_pos : 0 < y) (eps_pos : 0 < eps)
    (controlled : |g y - g x| ≤ signalTolerance g eps x) :
    |Real.log y - Real.log x| ≤ eps := by
  sorry

theorem preserve_grid_moments_locally {j : ℕ} (first step : ℝ)
    (step_pos : 0 < step) (exponents : Fin j → ℝ → ℝ)
    (exponents_pos : ∀ i, 0 < exponents i 0)
    (different : Function.Injective fun i => exponents i 0)
    (cont : ∀ i, ContinuousAt (exponents i) 0)
    (w : Fin (j + 2) → ℝ) (pos : ∀ i, 0 < w i)
    (unit : ∑ i, w i = 1)
    (mean : ∑ i, w i * rateAt first step i = 1) :
    ∀ᶠ t in nhds (0 : ℝ), ∃ w' : Fin (j + 2) → ℝ,
      (∀ i, 0 < w' i) ∧ (∑ i, w' i = 1) ∧
      (∑ i, w' i * rateAt first step i = 1) ∧
      (∀ a, moment w' first step (exponents a t) =
        moment w first step (exponents a 0)) := by
  sorry

theorem jc_star_matching_law {L : Type*} [Fintype L] [DecidableEq L] {m : ℕ}
    (first step : ℝ) (p q : L → ℝ) (w z : Fin m → ℝ)
    (unit_w : ∑ i, w i = 1) (unit_z : ∑ i, z i = 1)
    (equal : ∀ S : Finset L, 2 ≤ S.card →
      moment w first step (∑ x ∈ S, p x) = moment z first step (∑ x ∈ S, q x)) :
    ∀ obs, jcStarLaw w first step p obs = jcStarLaw z first step q obs := by
  sorry

theorem bounded_rate_log_stretch {I : Type*} [Fintype I] [Nonempty I]
    (accepted : Set (I → ℝ)) (nonempty : accepted.Nonempty)
    (scale : ∀ y ∈ accepted, ∀ k : ℝ, (fun i => y i + k) ∈ accepted)
    (x y : I → ℝ) (gap : ℝ)
    (between : ∀ i, x i - gap ≤ y i ∧ y i ≤ x i) :
    |logStretch accepted x - logStretch accepted y| ≤ gap / 2 := by
  sorry

end ClockStretchChallenge
