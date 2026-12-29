module

public import TripletMin

@[expose] public section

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

open Finset
variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}
variable {c' : ℕ} {C : Fin c' → Finset α}

theorem tree_legal (ht : Tree S T) : ∀ t ∈ T, IsTriple S t := by
  exact TripletMin.tree_legal ht

theorem root_count {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    (display S K f).card = ∑ A ∈ K, fee S (fun A => (f A).card) A := by
  exact TripletMin.root_count sp sub

theorem triple_unique (ht : Tree S T) :
    Set.InjOn (fun t : Finset α × α => insert t.2 t.1) (T : Set (Finset α × α)) := by
  exact TripletMin.triple_unique ht

theorem resolution_bound (ht : Tree S T) : T.card ≤ S.card.choose 3 := by
  exact TripletMin.resolution_bound ht

theorem root_feasible {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    onSet R S ⊆ display S K f ↔
      ∀ A ∈ K, Unsplittable R S A ∧ onSet R A ⊆ f A := by
  exact TripletMin.root_feasible sp sub

theorem enumeration (R : Profile α) (S : Finset α) :
    Components R S (enumCells R S) := by
  exact TripletMin.enumeration R S

theorem closed_iff (h : Components R S C) (a : A ⊆ S) :
    Unsplittable R S A ↔ ∃ U, mergeBlocks C U = A := by
  exact TripletMin.closed_iff h a

theorem merge_split (h : Components R S C) {Q : Finset (Finset (Fin c'))}
    (hq : UnorderedPartition Q) (ht : 2 ≤ Q.card) :
    Split S (Q.image (mergeBlocks C)) ∧
      ∀ A ∈ Q.image (mergeBlocks C), Unsplittable R S A := by
  exact TripletMin.merge_split h hq ht

theorem split_lift (h : Components R S C) (hs : 2 ≤ S.card) {K : Finset (Finset α)}
    (sp : Split S K) (closed : ∀ A ∈ K, Unsplittable R S A) :
    ∃ Q, UnorderedPartition Q ∧ 2 ≤ Q.card ∧ Q.image (mergeBlocks C) = K := by
  exact TripletMin.split_lift h hs sp closed

theorem entry_le {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (zero : opt ∅ = 0) (hq : q ≤ cap) :
    entry R cap S opt ≤ q ↔
      ∃ K : Finset (Finset α), Split S K ∧ (∀ A ∈ K, Unsplittable R S A) ∧
        (∑ A ∈ K, fee S opt A) ≤ q := by
  exact TripletMin.entry_le hs zero hq

theorem decision_split {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (ih : ∀ A ⊂ S, A.Nonempty → ∀ b ≤ cap, opt A ≤ b ↔ decision R A b)
    (hq : q ≤ cap) (zero : opt ∅ = 0) :
    entry R cap S opt ≤ q ↔ decision R S q := by
  exact TripletMin.decision_split hs ih hq zero

theorem table_correct {cap k q : ℕ} (hne : S.Nonempty) (hk : S.card ≤ k)
    (hq : q ≤ cap) :
    table R cap k S ≤ q ↔ decision R S q := by
  exact TripletMin.table_correct hne hk hq

theorem optimum {cap : ℕ} (hne : S.Nonempty) (hc : S.card.choose 3 ≤ cap)
    (hr : ∀ t ∈ R, IsTriple S t) :
    let v := table R cap S.card S
    (v ≤ cap ↔ ∃ T, Tree S T ∧ R ⊆ T) ∧
      (v ≤ cap → ∃ T, Tree S T ∧ R ⊆ T ∧ T.card = v ∧
        ∀ U, Tree S U → R ⊆ U → v - R.card ≤ U.card - R.card) := by
  exact TripletMin.optimum hne hc hr

theorem local_work (R : Profile α) (S : Finset α) :
    componentWork S (fun Z => (cells R Z).card) ≤ 3 ^ S.card := by
  exact TripletMin.local_work R S

theorem cells_union (R : Profile α) (A B : Finset α) :
    (cells R (A ∪ B)).card ≤ (cells R A).card + (cells R B).card := by
  exact TripletMin.cells_union R A B

theorem work_union (R : Profile α) (A B : Finset α) :
    componentWork (A ∪ B) (fun Z => (cells R Z).card) ≤
      componentWork A (fun Z => (cells R Z).card) *
      componentWork B (fun Z => (cells R Z).card) := by
  exact TripletMin.work_union R A B

theorem work_triple {t : Finset α × α} (ht : t ∈ R) (h : IsTriple S t)
    (hs : S.card = 3) : componentWork S (fun Z => (cells R Z).card) ≤ 23 := by
  exact TripletMin.work_triple ht h hs

theorem packing_bound {P : Finset (Finset α)}
    (hp : ∀ Z ∈ P, Z ⊆ S ∧ Z.card = 3 ∧ ∃ t ∈ R, IsTriple Z t)
    (hd : (P : Set (Finset α)).PairwiseDisjoint id) :
    componentWork S (fun Z => (cells R Z).card) ≤
      (23 : ℝ) ^ P.card * 3 ^ (S.card - 3 * P.card) := by
  exact TripletMin.packing_bound hp hd

end
end TripletMinChallenge
