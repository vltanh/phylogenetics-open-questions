import SpeciesPrior.Model

open SpeciesPrior

namespace SpeciesPriorChallenge

theorem likelihood_counts {n : ℕ} (x : ℚ) (tree : Topology) (data : Reports n) :
    wordProbability x tree data = factor n (count data tree) x := by
  sorry

theorem evidence_strict {n c d : ℕ} (support : Finset ℚ) (weight : ℚ → ℚ)
    (hp : IsPrior support weight 0 1)
    (hi : ∃ x ∈ support, 0 < x ∧ x < 1 ∧ 0 < weight x)
    (hcounts : c < d ∧ d ≤ n) :
    evidence support weight n c < evidence support weight n d := by
  sorry

theorem uniform_topology_map {n : ℕ} (support : Finset ℚ) (weight : ℚ → ℚ)
    (data : Reports n) (i : Topology)
    (hp : IsPrior support weight 0 1)
    (hi : ∃ x ∈ support, 0 < x ∧ x < 1 ∧ 0 < weight x) :
    (∀ j, evidence support weight n (count data j) ≤
      evidence support weight n (count data i)) ↔ i ∈ modalSet (count data) := by
  sorry

theorem finite_sample_formula {n : ℕ} (x : ℚ) (hx : 0 ≤ x ∧ x ≤ 1) :
    exactAccuracy (n := n) x 0 countRule = binomialAccuracy n x := by
  sorry

theorem minimax_topology_rule {n : ℕ} (x : ℚ) (rule : Reports n → Topology → ℚ)
    (hx : 0 < x ∧ x < 1)
    (hr : ∀ data, (∀ j, 0 ≤ rule data j) ∧ ∑ j, rule data j = 1) :
    ∃ tree, exactAccuracy x tree rule ≤ exactAccuracy (n := n) x tree countRule := by
  sorry

theorem sharp_endpoint_test {n : ℕ} (data : Reports n) (π : Topology → ℚ)
    (i : Topology) (lo hi : ℚ) (hlo : 0 < lo) (hordered : lo ≤ hi)
    (hhi : hi < 1) (hπ : ∀ j, 0 < π j) :
    (∀ support weight, IsPrior support weight lo hi →
      ∀ j, π j * evidence support weight n (count data j) ≤
        π i * evidence support weight n (count data i)) ↔
    (∀ j, π j ≤ π i * endpointOdds lo hi ((count data i : ℤ) - count data j)) := by
  sorry

theorem beta_integral_basis (a b n c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : c ≤ n) :
    betaEvidence a b n c = alternatingEvidence a b n c := by
  sorry

theorem beta_internal_mean (a b n c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : c ≤ n) :
    betaPosteriorMean a b n c =
      (a : ℚ) / (a + b : ℕ) * alternatingEvidence (a + 1) b n c /
        alternatingEvidence a b n c := by
  sorry

end SpeciesPriorChallenge
