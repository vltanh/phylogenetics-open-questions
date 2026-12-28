import CircularReversalMean.Model

open scoped BigOperators

open CircularReversalMean

namespace CircularReversalMeanChallenge

theorem boundedHitSet {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hist : History (n - 1) k) (hdef : 0 < deficit hist) :
    (hitSet hist).card ≤ 2 * k - 2 := by
  sorry

theorem exactDeficit (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    totalDeficit n k = ∑ s ∈ Finset.Icc 2 (min n (2 * k - 2)), n.choose s * coefficient s k := by
  sorry

theorem coefficientInversion (s k : ℕ) (hk : 2 ≤ k) :
    (coefficient s k : ℤ) =
      ∑ r ∈ Finset.Icc 2 s, (-1 : ℤ) ^ (s - r) * s.choose r * totalDeficit r k := by
  sorry

theorem deficitLaw (n k j : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (hj : 0 < j) :
    deficitProbability n k j =
      (∑ s ∈ Finset.Icc 2 (min n (2 * k - 2)), (n.choose s : ℝ) * lawCoefficient s k j) /
        ((n.choose 2 : ℝ) ^ k) := by
  sorry

theorem topCoefficient (k : ℕ) (hk : 2 ≤ k) :
    let s := 2 * k - 2
    let b := (2 : ℝ) ^ k * coefficient s k / s.factorial
    4 * ((k : ℝ) - 1) ≤ b ∧ b ≤ 2 * k * ((k : ℝ) - 1) := by
  sorry

theorem earlyCoefficients :
    coefficient 2 2 = 2 ∧
      coefficient 2 3 = 2 ∧ coefficient 3 3 = 36 ∧ coefficient 4 3 = 32 ∧
      coefficient 2 4 = 4 ∧ coefficient 3 4 = 192 ∧ coefficient 4 4 = 1596 ∧
      coefficient 5 4 = 2130 ∧ coefficient 6 4 = 924 := by
  sorry

theorem sparseBound (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hrange : 2 * (k - 1) < n - 1) :
    meanDeficit n k ≤ 2 * connectionSum n k ∧
    1 - deficitProbability n k 0 ≤ connectionSum n k ∧
    2 * connectionSum n k ≤
      ((k : ℝ) * ((k : ℝ) - 1)) /
        ((n.choose 2 : ℝ) * (1 - 2 * ((k : ℝ) - 1) / ((n : ℝ) - 1))) := by
  sorry

end CircularReversalMeanChallenge
