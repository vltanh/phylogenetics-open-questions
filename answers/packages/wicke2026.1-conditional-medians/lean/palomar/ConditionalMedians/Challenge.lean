import ConditionalMedians.Model

open scoped BigOperators

namespace ConditionalMediansDraft

theorem symmetric_component_identity {I C : Type*} [Fintype I] [DecidableEq C]
    (weights : I → ℚ) (profile : I → Finset C) (candidate : Finset C) :
    distanceLoss weights profile candidate =
      (∑ i, weights i * ((profile i).card : ℚ)) +
      (∑ i, weights i) * (candidate.card : ℚ) -
      2 * ∑ c ∈ candidate, support weights profile c := by
  sorry

theorem fixed_scaffold_median {I O H : Type*} [Fintype I]
    [DecidableEq O] [DecidableEq H]
    (w : I → ℚ) (orders : I → Finset O) (hybrids : I → Finset H)
    (bestOrder otherOrder : Finset O) (bestHybrid otherHybrid : Finset H)
    (orderCount : bestOrder.card = otherOrder.card)
    (hybridCount : bestHybrid.card = otherHybrid.card)
    (orderMode : (∑ c ∈ otherOrder, support w orders c) ≤
      ∑ c ∈ bestOrder, support w orders c)
    (hybridMode : (∑ c ∈ otherHybrid, support w hybrids c) ≤
      ∑ c ∈ bestHybrid, support w hybrids c)
    (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    a * distanceLoss w orders bestOrder + b * distanceLoss w hybrids bestHybrid ≤
      a * distanceLoss w orders otherOrder + b * distanceLoss w hybrids otherHybrid := by
  sorry

theorem component_regret (weight support : ℚ) (selected : Bool)
    (he : 0 ≤ support ∧ support ≤ weight) :
    featureLoss weight support selected - min support (weight-support) =
      if (selected = true ∧ 2*support < weight) ∨
        (selected = false ∧ weight < 2*support) then
        |2*support-weight| else 0 := by
  sorry

theorem weighted_global_counterexample_family (blob circle hybrid : ℚ)
    (hb : 0 < blob) (hc : 0 < circle) (hh : 0 < hybrid) :
    ∃ multiplicity : ℕ, 0 < multiplicity ∧
      0 < (11*(multiplicity : ℚ)-1)*circle +
        (9*(multiplicity : ℚ)-1)*hybrid - blob := by
  sorry

theorem fixed_scaffold_jaccard_witness :
    threeOrderLoss circle00 = 4 ∧ threeOrderLoss circle01 = 11/3 := by
  sorry

theorem unique_minimum_reinforcement {C : Type*} (loss1 loss2 : C → ℚ)
    (candidate : C) (h1 : ∀ other, other ≠ candidate → loss1 candidate < loss1 other)
    (h2 : ∀ other, other ≠ candidate → loss2 candidate < loss2 other) :
    ∀ other, other ≠ candidate →
      loss1 candidate + loss2 candidate < loss1 other + loss2 other := by
  sorry

theorem root_score_edge_delta {B V : Type*} [Fintype B] [DecidableEq B]
    (base : ℚ) (gap : B → ℚ) (side : B → V → Bool) (beforeRoot afterRoot : V)
    (changed : Finset B) (hs : ∀ b, b ∉ changed → side b beforeRoot = side b afterRoot) :
    rootScore base gap side afterRoot - rootScore base gap side beforeRoot =
      ∑ b ∈ changed,
        ((if side b beforeRoot then gap b else 0) - (if side b afterRoot then gap b else 0)) := by
  sorry

end ConditionalMediansDraft
