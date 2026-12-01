import TripletMin.Main

open scoped BigOperators
open PartitionIE TripletMin

namespace TripletMinChallenge
noncomputable section
attribute [local instance] Classical.propDecidable
variable {c r : ℕ}

theorem degree_rigidity (N q : ℕ) (w : Weights c r) (p : Plan c r)
    (hq : q ≤ N) (hc : Covers p) :
    encodedDegree N w p = (N + 1) * c + q ↔
      ExactPartition p ∧ totalCost w p = q := by
  exact PartitionIE.degree_rigidity N q w p hq hc

theorem signedPolynomial_eq_covers (N : ℕ) (F : Families c r)
    (w : Weights c r) :
    signedPolynomial N F w =
      ∑ p : Plan c r,
        if Covers p ∧ Allowed F p then Polynomial.X ^ encodedDegree N w p else 0 := by
  exact PartitionIE.signedPolynomial_eq_covers N F w

theorem coefficient_eq_count (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    (signedPolynomial N F w).coeff ((N + 1) * c + q) =
      ((Finset.univ.filter (Good F w q)).card : ℤ) := by
  exact PartitionIE.coefficient_eq_count N q F w hq

theorem coefficient_pos_iff (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    0 < (signedPolynomial N F w).coeff ((N + 1) * c + q) ↔
      ∃ p : Plan c r, Good F w q p := by
  exact PartitionIE.coefficient_pos_iff N q F w hq

theorem algebraicCosts_eq_feasibleCosts (N : ℕ) (F : Families c r)
    (w : Weights c r) : algebraicCosts N F w = feasibleCosts N F w := by
  exact PartitionIE.algebraicCosts_eq_feasibleCosts N F w

theorem witness_split_iff (F : Families c r) (w : Weights c r)
    (q : ℕ) (j : Fin r) (x : Fin c) :
    (∃ p : Plan c r, Good F w q p) ↔
      (∃ p : Plan c r, Good (refine F j x true) w q p) ∨
      (∃ p : Plan c r, Good (refine F j x false) w q p) := by
  exact PartitionIE.witness_split_iff F w q j x

theorem component_count_le {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (h : ComponentPartition S blocks) : c ≤ S.card := by
  exact TripletMin.component_count_le S blocks h

theorem totalCost_eq_joinScore {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (p : PartitionIE.Plan c r) :
    PartitionIE.totalCost (localWeights S blocks opt) p = joinScore S blocks opt p := by
  exact TripletMin.totalCost_eq_joinScore S blocks opt p

theorem empty_child_cost {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) : childCost S blocks opt ∅ = 0 := by
  exact TripletMin.empty_child_cost S blocks opt hzero

theorem local_coefficient_iff {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hq : q ≤ cap) :
    0 < (localPolynomial (r := r) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ p : PartitionIE.Plan c r,
        PartitionIE.Allowed (localFamilies S blocks) p ∧
          PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q := by
  exact TripletMin.local_coefficient_iff cap q S blocks opt hq

theorem stepCosts_eq_algebraicCosts {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) :
    stepCosts (r := r) cap S blocks opt =
      PartitionIE.algebraicCosts cap (localFamilies (r := r) S blocks)
        (localWeights S blocks opt) := by
  exact TripletMin.stepCosts_eq_algebraicCosts cap S blocks opt

theorem unordered_partition_padding {c : ℕ} (Q : Finset (Finset (Fin c)))
    (hQ : UnorderedPartition Q) :
    ∃ p : PartitionIE.Plan c c,
      PartitionIE.ExactPartition p ∧ planBlocks p = Q := by
  exact TripletMin.unordered_partition_padding Q hQ

theorem planBlocks_partition {c r : ℕ} (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) : UnorderedPartition (planBlocks p) := by
  exact TripletMin.planBlocks_partition p hp

theorem proper_partition_card_ge_two {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (hcover : PartitionIE.mergeBlocks blocks Finset.univ = S) (hc : 0 < c)
    (Q : Finset (Finset (Fin c))) (hQ : UnorderedPartition Q)
    (hproper : ∀ B ∈ Q, PartitionIE.mergeBlocks blocks B ⊂ S) :
    2 ≤ Q.card := by
  exact TripletMin.proper_partition_card_ge_two S blocks hcover hc Q hQ hproper

theorem joinScore_eq_sum_planBlocks {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) :
    joinScore S blocks opt p = ∑ B ∈ planBlocks p, childCost S blocks opt B := by
  exact TripletMin.joinScore_eq_sum_planBlocks S blocks opt hzero p hp

theorem local_plan_iff_unordered_partition {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hblocks : ComponentPartition S blocks) (hc : 0 < c) (hzero : opt ∅ = 0)
    (q : ℕ) :
    (∃ p : PartitionIE.Plan c c,
      PartitionIE.Allowed (localFamilies S blocks) p ∧
        PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  exact TripletMin.local_plan_iff_unordered_partition S blocks opt hblocks hc hzero q

theorem local_coefficient_iff_unordered_partition {α : Type*} [DecidableEq α]
    {c : ℕ} (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hblocks : ComponentPartition S blocks)
    (hc : 0 < c) (hzero : opt ∅ = 0) (hq : q ≤ cap) :
    0 < (localPolynomial (r := c) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  exact TripletMin.local_coefficient_iff_unordered_partition cap q S blocks opt hblocks hc hzero hq

theorem subset_weight_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ S ∈ U.powerset, (2 : ℝ) ^ S.card) = (3 : ℝ) ^ U.card := by
  exact TripletMin.subset_weight_sum U

theorem finite_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card) :
    PartitionIE.componentWork U c ≤ (3 : ℝ) ^ U.card := by
  exact TripletMin.finite_work_bound U c hc

theorem charged_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ) (charge : Finset α → ℝ)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card)
    (hcharge : ∀ S ∈ U.powerset, charge S ≤ factor * (2 : ℝ) ^ c S) :
    (∑ S ∈ U.powerset, charge S) ≤ factor * (3 : ℝ) ^ U.card := by
  exact TripletMin.charged_work_bound U c charge factor hf hc hcharge

theorem additional_order_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required ≤ b - required ↔ a ≤ b := by
  exact TripletMin.additional_order_iff required a b ha hb

theorem additional_equality_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required = b - required ↔ a = b := by
  exact TripletMin.additional_equality_iff required a b ha hb

end
end TripletMinChallenge
