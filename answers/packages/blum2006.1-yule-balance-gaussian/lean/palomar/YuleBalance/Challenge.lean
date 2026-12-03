import YuleBalance.Model

open YuleBalance MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace YuleBalanceChallenge

theorem exact_mean_and_variance_recursions (b : PlaneTree → ℝ) (n : ℕ)
    (hb : b .leaf = 0) (hn : 1 ≤ n) :
    mean b n = expectation n b +
      2 * n * ∑ k ∈ Finset.range n, expectation k b / ((k : ℝ) * (k + 1)) ∧
    variance b n = innovation b n +
      2 * n * ∑ k ∈ Finset.range n, innovation b k / ((k : ℝ) * (k + 1)) := by
  sorry

theorem bounded_toll_moment_limits (b : PlaneTree → ℝ) (hb : isBoundedToll b) :
    Summable (fun n : ℕ => |expectation n b / ((n : ℝ) * (n + 1))|) ∧
    Summable (fun n : ℕ => |innovation b n / ((n : ℝ) * (n + 1))|) ∧
    (∃ C : ℝ, ∀ n, |mean b n - (n : ℝ) * meanSlope b| ≤ C) ∧
    Filter.Tendsto (fun n : ℕ => variance b n / n) Filter.atTop (nhds (varianceSlope b)) := by
  sorry

theorem bounded_toll_gaussian (b : PlaneTree → ℝ) (hb : isBoundedToll b) :
    ∃ σ₂ : NNReal, (σ₂ : ℝ) = varianceSlope b ∧
      ∀ f : ℝ → ℝ, boundedContinuous f →
        Filter.Tendsto (fun n : ℕ =>
          expectation n (fun t =>
            f ((t.addToll b - (n : ℝ) * meanSlope b) / Real.sqrt n)))
          Filter.atTop (nhds (∫ x, f x ∂(gaussianReal 0 σ₂))) := by
  sorry

theorem balance_nonzero_variance (u : Fin 5 → ℝ) (hu : u ≠ 0) :
    0 < varianceSlope (linearToll u) := by
  sorry

theorem joint_balance_rates_gaussian (u : Fin 4 → ℝ) (hu : u ≠ 0) :
    ∃ σ₂ : NNReal, 0 < σ₂ ∧
      ∀ f : ℝ → ℝ, boundedContinuous f →
        Filter.Tendsto (fun n : ℕ =>
          expectation n (fun t =>
            f (Real.sqrt n * ∑ i, u i * (rates t i - rateCenter i))))
          Filter.atTop (nhds (∫ x, f x ∂(gaussianReal 0 σ₂))) := by
  sorry

end YuleBalanceChallenge
