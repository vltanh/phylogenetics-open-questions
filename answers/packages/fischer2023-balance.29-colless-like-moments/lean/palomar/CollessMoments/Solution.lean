module

public import CollessMoments.Main

public noncomputable section
namespace CollessMomentsChallenge
open CollessMoments
open scoped BigOperators

theorem weighted_size (f : ℕ → ℝ) (x : Tree) : x.weightedSize f = childSize f x.size :=
  CollessMoments.weighted_size f x

theorem published_mean (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    mean M t n = ∑ i ∈ Finset.Ico 1 n, prob M n i * splitValue M t n i :=
  CollessMoments.published_mean M t hs n hn

theorem published_variance (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ) (hn : 2 ≤ n) :
    variance M t n = rootVariance M t n + ∑ i ∈ Finset.Ico 1 n,
      prob M n i * (variance M t i + variance M t (n-i)) :=
  CollessMoments.published_variance M t hs n hn

theorem mean_clade_formula (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ) (hn : 1 ≤ n) :
    mean M t n = cladeSum M n (rootMean M t) :=
  CollessMoments.mean_clade_formula M t hs n hn

theorem variance_clade_formula (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ) (hn : 1 ≤ n) :
    variance M t n = cladeSum M n (rootVariance M t) :=
  CollessMoments.variance_clade_formula M t hs n hn

theorem four_leaf_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : clades M n 4 * prob M 4 2 * (1-prob M 4 2) *
      (t 1 2+t 1 3)^2 ≤ variance M t n :=
  CollessMoments.four_leaf_bound M t hs hz n hn

theorem linear_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)*(t 1 2+t 1 3)^2 /
      (if M = .yule then 45 else 80) ≤ variance M t n :=
  CollessMoments.linear_bound M t hs hz n hn

theorem zero_variance_iff (M : Model) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (D : ℝ → ℝ → ℝ) (hD : Dissimilarity D) (n : ℕ) (hn : 4 ≤ n) :
    variance M (splitToll f D) n = 0 ↔ f 0+f 2 = 0 :=
  CollessMoments.zero_variance_iff M f hf D hD n hn

theorem small_variance (M : Model) (t : Toll) (hs : Symmetric t) (n : ℕ)
    (hn : 1 ≤ n ∧ n ≤ 3) : variance M t n = 0 :=
  CollessMoments.small_variance M t hs n hn

theorem query_count (n : ℕ) (hn : 1 ≤ n) : (addresses n).card = (n-1)^2/4 :=
  CollessMoments.query_count n hn

theorem exact_mean_addresses (M : Model) (n : ℕ) (hn : 1 ≤ n) (q : Finset (ℕ × ℕ))
    (horder : ∀ x ∈ q, x.1 ≤ x.2) : determinesMean M n q ↔ addresses n ⊆ q :=
  CollessMoments.exact_mean_addresses M n hn q horder
end CollessMomentsChallenge
