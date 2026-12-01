module
public import ModelCov.Main
public noncomputable section
namespace ModelCovChallenge
open ModelCov Filter Topology
open scoped BigOperators

theorem daughterMean (q : Law) (hq : valid q) (n a b : ℕ) (hn : 2 ≤ n)
    (ha : 1 ≤ a) (hab : a ≤ b) :
    mean q (unitW (a,b)) n = clades q n (a+b) * unordered q a b := by
  apply ModelCov.daughterMean <;> assumption

theorem residualCovariance (q : Law) (hq : valid q) (n : ℕ) (hn : 1 ≤ n) (f g : Weight) :
    cov q n f g =
      ∑ k ∈ Finset.Icc 2 n, clades q n k *
        ∑ i ∈ Finset.Ico 1 k, q k i * resid q f k i * resid q g k i := by
  apply ModelCov.residualCovariance <;> assumption

theorem biasedGrowth (μ : Measure ℝ) (hm : IsProbabilityMeasure μ)
    (range : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (hn : 1 ≤ n) (f : Tree → ℝ) :
    valid (mixedQ μ) ∧ growth μ (n-1) (.leaf 1) f = avg (mixedQ μ) n f := by
  apply ModelCov.biasedGrowth <;> assumption

theorem flatMean (n : ℕ) (u : ℕ × ℕ) (hn : 1 ≤ n) (hu : 1 ≤ u.1 ∧ u.1 ≤ u.2) :
    mean pda (unitW u) n = pdaMean n u := by
  apply ModelCov.flatMean <;> assumption

theorem flatCovariance (n : ℕ) (u v : ℕ × ℕ) (hn : 1 ≤ n)
    (hu : 1 ≤ u.1 ∧ u.1 ≤ u.2) (hv : 1 ≤ v.1 ∧ v.1 ≤ v.2) :
    cov pda n (unitW u) (unitW v) = (if u=v then pdaMean n u else 0) +
      pdaMean n u * (pdaMean u.1 v + pdaMean u.2 v) +
      pdaMean n v * (pdaMean v.1 u + pdaMean v.2 u) + disjointTerm n u v -
      pdaMean n u * pdaMean n v := by
  apply ModelCov.flatCovariance <;> assumption

theorem zeroDirections (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) (f : Weight) :
    cov q n f f = 0 ↔ ∃ h : ℕ → ℝ, h 1 = 0 ∧ ∀ a b, supported q n a b →
      f (a,b) = h (a+b) - h a - h b := by
  apply ModelCov.zeroDirections <;> assumption

theorem supportedRank (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) :
    (daughterMatrix q n).rank = dCount q n - rCount q n := by
  apply ModelCov.supportedRank <;> assumption

theorem fullRanks (q : Law) (hq : valid q) (n : ℕ) (hn : 2 ≤ n) (all : fullSupport q n) :
    (daughterMatrix q n).rank = n^2/4 - (n-1) ∧ (cladeMatrix q n).rank = n-3 := by
  apply ModelCov.fullRanks <;> assumption
end ModelCovChallenge
