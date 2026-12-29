module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace PartitionIE

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Plan (c r : ℕ) := Fin r → Finset (Fin c)
abbrev Families (c r : ℕ) := Fin r → Finset (Finset (Fin c))
abbrev Weights (c r : ℕ) := Fin r → Finset (Fin c) → ℕ

def Allowed {c r : ℕ} (F : Families c r) (p : Plan c r) : Prop :=
  ∀ i, p i ∈ F i

def totalSize {c r : ℕ} (p : Plan c r) : ℕ := ∑ i, (p i).card

def totalCost {c r : ℕ} (w : Weights c r) (p : Plan c r) : ℕ :=
  ∑ i, w i (p i)

def multiplicity {c r : ℕ} (p : Plan c r) (x : Fin c) : ℕ :=
  (Finset.univ.filter fun i : Fin r => x ∈ p i).card

def Covers {c r : ℕ} (p : Plan c r) : Prop :=
  ∀ x : Fin c, ∃ i : Fin r, x ∈ p i

def ExactPartition {c r : ℕ} (p : Plan c r) : Prop :=
  ∀ x : Fin c, multiplicity p x = 1

def Good {c r : ℕ} (F : Families c r) (w : Weights c r)
    (q : ℕ) (p : Plan c r) : Prop :=
  Allowed F p ∧ ExactPartition p ∧ totalCost w p = q

def encodedWeight {c r : ℕ} (N : ℕ) (w : Weights c r)
    (i : Fin r) (B : Finset (Fin c)) : ℕ :=
  (N + 1) * B.card + w i B

def encodedDegree {c r : ℕ} (N : ℕ) (w : Weights c r)
    (p : Plan c r) : ℕ :=
  (N + 1) * totalSize p + totalCost w p

def planMonomial {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) (p : Plan c r) : Polynomial ℤ :=
  if Allowed F p then Polynomial.X ^ encodedDegree N w p else 0

def factor {c r : ℕ} (N : ℕ) (F : Families c r) (w : Weights c r)
    (i : Fin r) (Y : Finset (Fin c)) : Polynomial ℤ :=
  ∑ B : Finset (Fin c),
    if B ∈ F i ∧ Disjoint B Y then Polynomial.X ^ encodedWeight N w i B else 0

def signedPolynomial {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) : Polynomial ℤ :=
  ∑ Y ∈ (Finset.univ : Finset (Fin c)).powerset,
    (-1 : ℤ) ^ Y.card • ∏ i : Fin r, factor N F w i Y

def feasibleCosts {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun q => ∃ p : Plan c r, Good F w q p

def algebraicCosts {c r : ℕ} (N : ℕ) (F : Families c r)
    (w : Weights c r) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun q =>
    0 < (signedPolynomial N F w).coeff ((N + 1) * c + q)

def refine {c r : ℕ} (F : Families c r) (j : Fin r) (x : Fin c)
    (present : Bool) : Families c r :=
  fun i => if i = j then (F i).filter (fun B => decide (x ∈ B) = present) else F i

def missing (c r : ℕ) (x : Fin c) : Finset (Plan c r) :=
  Finset.univ.filter fun p => ∀ i, x ∉ p i

def componentWork {α : Type*} [DecidableEq α] (U : Finset α)
    (c : Finset α → ℕ) : ℝ :=
  ∑ S ∈ U.powerset, (2 : ℝ) ^ c S

def mergeBlocks {α : Type*} [DecidableEq α] {c : ℕ}
    (blocks : Fin c → Finset α) (B : Finset (Fin c)) : Finset α :=
  B.biUnion blocks

def permittedBlocks {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) : Finset (Finset (Fin c)) :=
  Finset.univ.filter fun B => B = ∅ ∨ mergeBlocks blocks B ⊂ S

end
end PartitionIE

open scoped BigOperators

namespace TripletMin
noncomputable section
attribute [local instance] Classical.propDecidable

def ComponentPartition {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) : Prop :=
  (∀ i, (blocks i).Nonempty) ∧
    (∀ i, blocks i ⊆ S) ∧
    (Pairwise fun i j => Disjoint (blocks i) (blocks j)) ∧
    PartitionIE.mergeBlocks blocks Finset.univ = S

def childCost {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (B : Finset (Fin c)) : ℕ :=
  opt (PartitionIE.mergeBlocks blocks B) +
    (PartitionIE.mergeBlocks blocks B).card.choose 2 *
      (S.card - (PartitionIE.mergeBlocks blocks B).card)

def joinScore {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (p : PartitionIE.Plan c r) : ℕ :=
  (∑ i, opt (PartitionIE.mergeBlocks blocks (p i))) +
    ∑ i, (PartitionIE.mergeBlocks blocks (p i)).card.choose 2 *
      (S.card - (PartitionIE.mergeBlocks blocks (p i)).card)

def localFamilies {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) : PartitionIE.Families c r :=
  fun _ => PartitionIE.permittedBlocks S blocks

def localWeights {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ) :
    PartitionIE.Weights c r := fun _ => childCost S blocks opt

def localPolynomial {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) : Polynomial ℤ :=
  PartitionIE.signedPolynomial cap (localFamilies (r := r) S blocks)
    (localWeights S blocks opt)

def stepCosts {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) : Finset ℕ :=
  (Finset.range (cap + 1)).filter fun q =>
    ∃ p : PartitionIE.Plan c r,
      PartitionIE.Allowed (localFamilies S blocks) p ∧
        PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q

/-- An unordered partition of the component indices into nonempty blocks. -/
def UnorderedPartition {c : ℕ} (Q : Finset (Finset (Fin c))) : Prop :=
  (∀ B ∈ Q, B.Nonempty) ∧
    (Q : Set (Finset (Fin c))).PairwiseDisjoint id ∧
    Q.biUnion id = Finset.univ

/-- Delete the padding slots and forget the order. -/
def planBlocks {c r : ℕ} (p : PartitionIE.Plan c r) : Finset (Finset (Fin c)) :=
  (Finset.univ.filter fun i => (p i).Nonempty).image p

open Finset PartitionIE

abbrev Profile (α : Type*) := Finset (Finset α × α)

variable {α : Type*} [DecidableEq α]

def IsTriple (S : Finset α) (t : Finset α × α) : Prop :=
  t.1 ⊆ S ∧ t.1.card = 2 ∧ t.2 ∈ S ∧ t.2 ∉ t.1

def onSet (R : Profile α) (S : Finset α) : Profile α :=
  R.filter (IsTriple S)

def Split (S : Finset α) (K : Finset (Finset α)) : Prop :=
  (∀ A ∈ K, A.Nonempty ∧ A ⊂ S) ∧
    (K : Set (Finset α)).PairwiseDisjoint id ∧ K.biUnion id = S

def branch (S A : Finset α) (T : Profile α) : Profile α :=
  T ∪ (A.powersetCard 2 ×ˢ (S \ A))

def display (S : Finset α) (K : Finset (Finset α))
    (children : Finset α → Profile α) : Profile α :=
  K.biUnion fun A => branch S A (children A)

/-- A derivation describes a rooted tree and its complete displayed triplet set.
A split partitions the leaf set into proper nonempty child sets. -/
inductive Tree : Finset α → Profile α → Prop
  | leaf (x : α) : Tree {x} ∅
  | root {S : Finset α} {K : Finset (Finset α)} {children : Finset α → Profile α}
      (hs : 2 ≤ S.card) (split : Split S K) (sub : ∀ A ∈ K, Tree A (children A)) :
      Tree S (display S K children)

def Unsplittable (R : Profile α) (S A : Finset α) : Prop :=
  ∀ t ∈ onSet R S, ∀ x ∈ t.1, ∀ y ∈ t.1, x ∈ A ↔ y ∈ A

def cell (R : Profile α) (S : Finset α) (x : α) : Finset α :=
  S.filter fun y => ∀ A, Unsplittable R S A → (x ∈ A ↔ y ∈ A)

def Components (R : Profile α) (S : Finset α) {c : ℕ} (C : Fin c → Finset α) : Prop :=
  ComponentPartition S C ∧ (∀ x ∈ S, ∃ i, C i = cell R S x)

def cells (R : Profile α) (S : Finset α) := S.image (cell R S)
def enumCells (R : Profile α) (S : Finset α) (i : Fin (cells R S).card) : Finset α :=
  ((cells R S).equivFin.symm i).val

def fee (S : Finset α) (opt : Finset α → ℕ) (A : Finset α) :=
  opt A + A.card.choose 2 * (S.card - A.card)

def decision (R : Profile α) (S : Finset α) (q : ℕ) : Prop :=
  ∃ T, Tree S T ∧ onSet R S ⊆ T ∧ T.card ≤ q

def entry (R : Profile α) (cap : ℕ) (S : Finset α) (opt : Finset α → ℕ) : ℕ :=
  let answers := PartitionIE.algebraicCosts cap
    (localFamilies (r := (cells R S).card) S (enumCells R S))
    (localWeights S (enumCells R S) opt)
  (insert (cap + 1) answers).min' (Finset.insert_nonempty _ _)

def table (R : Profile α) (cap : ℕ) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | k + 1, S => if S.card ≤ 1 then 0 else entry R cap S (table R cap k)

end
end TripletMin

open scoped BigOperators
open PartitionIE TripletMin

set_option linter.unusedVariables false
set_option warn.sorry false

namespace TripletMinChallenge
noncomputable section
attribute [local instance] Classical.propDecidable
variable {c r : ℕ}

theorem degree_rigidity (N q : ℕ) (w : Weights c r) (p : Plan c r)
    (hq : q ≤ N) (hc : Covers p) :
    encodedDegree N w p = (N + 1) * c + q ↔
      ExactPartition p ∧ totalCost w p = q := by
  sorry

theorem signedPolynomial_eq_covers (N : ℕ) (F : Families c r)
    (w : Weights c r) :
    signedPolynomial N F w =
      ∑ p : Plan c r,
        if Covers p ∧ Allowed F p then Polynomial.X ^ encodedDegree N w p else 0 := by
  sorry

theorem coefficient_eq_count (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    (signedPolynomial N F w).coeff ((N + 1) * c + q) =
      ((Finset.univ.filter (Good F w q)).card : ℤ) := by
  sorry

theorem coefficient_pos_iff (N q : ℕ) (F : Families c r)
    (w : Weights c r) (hq : q ≤ N) :
    0 < (signedPolynomial N F w).coeff ((N + 1) * c + q) ↔
      ∃ p : Plan c r, Good F w q p := by
  sorry

theorem algebraicCosts_eq_feasibleCosts (N : ℕ) (F : Families c r)
    (w : Weights c r) : algebraicCosts N F w = feasibleCosts N F w := by
  sorry

theorem witness_split_iff (F : Families c r) (w : Weights c r)
    (q : ℕ) (j : Fin r) (x : Fin c) :
    (∃ p : Plan c r, Good F w q p) ↔
      (∃ p : Plan c r, Good (refine F j x true) w q p) ∨
      (∃ p : Plan c r, Good (refine F j x false) w q p) := by
  sorry

theorem component_count_le {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (h : ComponentPartition S blocks) : c ≤ S.card := by
  sorry

theorem totalCost_eq_joinScore {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (p : PartitionIE.Plan c r) :
    PartitionIE.totalCost (localWeights S blocks opt) p = joinScore S blocks opt p := by
  sorry

theorem empty_child_cost {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) : childCost S blocks opt ∅ = 0 := by
  sorry

theorem local_coefficient_iff {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hq : q ≤ cap) :
    0 < (localPolynomial (r := r) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ p : PartitionIE.Plan c r,
        PartitionIE.Allowed (localFamilies S blocks) p ∧
          PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q := by
  sorry

theorem stepCosts_eq_algebraicCosts {α : Type*} [DecidableEq α] {c r : ℕ}
    (cap : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) :
    stepCosts (r := r) cap S blocks opt =
      PartitionIE.algebraicCosts cap (localFamilies (r := r) S blocks)
        (localWeights S blocks opt) := by
  sorry

theorem unordered_partition_padding {c : ℕ} (Q : Finset (Finset (Fin c)))
    (hQ : UnorderedPartition Q) :
    ∃ p : PartitionIE.Plan c c,
      PartitionIE.ExactPartition p ∧ planBlocks p = Q := by
  sorry

theorem planBlocks_partition {c r : ℕ} (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) : UnorderedPartition (planBlocks p) := by
  sorry

theorem proper_partition_card_ge_two {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α)
    (hcover : PartitionIE.mergeBlocks blocks Finset.univ = S) (hc : 0 < c)
    (Q : Finset (Finset (Fin c))) (hQ : UnorderedPartition Q)
    (hproper : ∀ B ∈ Q, PartitionIE.mergeBlocks blocks B ⊂ S) :
    2 ≤ Q.card := by
  sorry

theorem joinScore_eq_sum_planBlocks {α : Type*} [DecidableEq α] {c r : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hzero : opt ∅ = 0) (p : PartitionIE.Plan c r)
    (hp : PartitionIE.ExactPartition p) :
    joinScore S blocks opt p = ∑ B ∈ planBlocks p, childCost S blocks opt B := by
  sorry

theorem local_plan_iff_unordered_partition {α : Type*} [DecidableEq α] {c : ℕ}
    (S : Finset α) (blocks : Fin c → Finset α) (opt : Finset α → ℕ)
    (hblocks : ComponentPartition S blocks) (hc : 0 < c) (hzero : opt ∅ = 0)
    (q : ℕ) :
    (∃ p : PartitionIE.Plan c c,
      PartitionIE.Allowed (localFamilies S blocks) p ∧
        PartitionIE.ExactPartition p ∧ joinScore S blocks opt p = q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  sorry

theorem local_coefficient_iff_unordered_partition {α : Type*} [DecidableEq α]
    {c : ℕ} (cap q : ℕ) (S : Finset α) (blocks : Fin c → Finset α)
    (opt : Finset α → ℕ) (hblocks : ComponentPartition S blocks)
    (hc : 0 < c) (hzero : opt ∅ = 0) (hq : q ≤ cap) :
    0 < (localPolynomial (r := c) cap S blocks opt).coeff ((cap + 1) * c + q) ↔
      ∃ Q : Finset (Finset (Fin c)), UnorderedPartition Q ∧ 2 ≤ Q.card ∧
        (∑ B ∈ Q, childCost S blocks opt B) = q := by
  sorry

theorem subset_weight_sum {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ S ∈ U.powerset, (2 : ℝ) ^ S.card) = (3 : ℝ) ^ U.card := by
  sorry

theorem finite_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card) :
    PartitionIE.componentWork U c ≤ (3 : ℝ) ^ U.card := by
  sorry

theorem charged_work_bound {α : Type*} [DecidableEq α]
    (U : Finset α) (c : Finset α → ℕ) (charge : Finset α → ℝ)
    (factor : ℝ) (hf : 0 ≤ factor)
    (hc : ∀ S ∈ U.powerset, c S ≤ S.card)
    (hcharge : ∀ S ∈ U.powerset, charge S ≤ factor * (2 : ℝ) ^ c S) :
    (∑ S ∈ U.powerset, charge S) ≤ factor * (3 : ℝ) ^ U.card := by
  sorry

theorem additional_order_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required ≤ b - required ↔ a ≤ b := by
  sorry

theorem additional_equality_iff (required a b : ℕ)
    (ha : required ≤ a) (hb : required ≤ b) :
    a - required = b - required ↔ a = b := by
  sorry

open Finset
variable {α : Type*} [DecidableEq α] {S A B : Finset α} {R T : Profile α}
variable {c' : ℕ} {C : Fin c' → Finset α}

theorem tree_legal (ht : Tree S T) : ∀ t ∈ T, IsTriple S t := by
  sorry

theorem root_count {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    (display S K f).card = ∑ A ∈ K, fee S (fun A => (f A).card) A := by
  sorry

theorem triple_unique (ht : Tree S T) :
    Set.InjOn (fun t : Finset α × α => insert t.2 t.1) (T : Set (Finset α × α)) := by
  sorry

theorem resolution_bound (ht : Tree S T) : T.card ≤ S.card.choose 3 := by
  sorry

theorem root_feasible {K : Finset (Finset α)} {f : Finset α → Profile α}
    (sp : Split S K) (sub : ∀ A ∈ K, Tree A (f A)) :
    onSet R S ⊆ display S K f ↔
      ∀ A ∈ K, Unsplittable R S A ∧ onSet R A ⊆ f A := by
  sorry

theorem enumeration (R : Profile α) (S : Finset α) :
    Components R S (enumCells R S) := by
  sorry

theorem closed_iff (h : Components R S C) (a : A ⊆ S) :
    Unsplittable R S A ↔ ∃ U, mergeBlocks C U = A := by
  sorry

theorem merge_split (h : Components R S C) {Q : Finset (Finset (Fin c'))}
    (hq : UnorderedPartition Q) (ht : 2 ≤ Q.card) :
    Split S (Q.image (mergeBlocks C)) ∧
      ∀ A ∈ Q.image (mergeBlocks C), Unsplittable R S A := by
  sorry

theorem split_lift (h : Components R S C) (hs : 2 ≤ S.card) {K : Finset (Finset α)}
    (sp : Split S K) (closed : ∀ A ∈ K, Unsplittable R S A) :
    ∃ Q, UnorderedPartition Q ∧ 2 ≤ Q.card ∧ Q.image (mergeBlocks C) = K := by
  sorry

theorem entry_le {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (zero : opt ∅ = 0) (hq : q ≤ cap) :
    entry R cap S opt ≤ q ↔
      ∃ K : Finset (Finset α), Split S K ∧ (∀ A ∈ K, Unsplittable R S A) ∧
        (∑ A ∈ K, fee S opt A) ≤ q := by
  sorry

theorem decision_split {cap q : ℕ} {opt : Finset α → ℕ} (hs : 2 ≤ S.card)
    (ih : ∀ A ⊂ S, A.Nonempty → ∀ b ≤ cap, opt A ≤ b ↔ decision R A b)
    (hq : q ≤ cap) (zero : opt ∅ = 0) :
    entry R cap S opt ≤ q ↔ decision R S q := by
  sorry

theorem table_correct {cap k q : ℕ} (hne : S.Nonempty) (hk : S.card ≤ k)
    (hq : q ≤ cap) :
    table R cap k S ≤ q ↔ decision R S q := by
  sorry

theorem optimum {cap : ℕ} (hne : S.Nonempty) (hc : S.card.choose 3 ≤ cap)
    (hr : ∀ t ∈ R, IsTriple S t) :
    let v := table R cap S.card S
    (v ≤ cap ↔ ∃ T, Tree S T ∧ R ⊆ T) ∧
      (v ≤ cap → ∃ T, Tree S T ∧ R ⊆ T ∧ T.card = v ∧
        ∀ U, Tree S U → R ⊆ U → v - R.card ≤ U.card - R.card) := by
  sorry

theorem local_work (R : Profile α) (S : Finset α) :
    componentWork S (fun Z => (cells R Z).card) ≤ 3 ^ S.card := by
  sorry

theorem cells_union (R : Profile α) (A B : Finset α) :
    (cells R (A ∪ B)).card ≤ (cells R A).card + (cells R B).card := by
  sorry

theorem work_union (R : Profile α) (A B : Finset α) :
    componentWork (A ∪ B) (fun Z => (cells R Z).card) ≤
      componentWork A (fun Z => (cells R Z).card) *
      componentWork B (fun Z => (cells R Z).card) := by
  sorry

theorem work_triple {t : Finset α × α} (ht : t ∈ R) (h : IsTriple S t)
    (hs : S.card = 3) : componentWork S (fun Z => (cells R Z).card) ≤ 23 := by
  sorry

theorem packing_bound {P : Finset (Finset α)}
    (hp : ∀ Z ∈ P, Z ⊆ S ∧ Z.card = 3 ∧ ∃ t ∈ R, IsTriple Z t)
    (hd : (P : Set (Finset α)).PairwiseDisjoint id) :
    componentWork S (fun Z => (cells R Z).card) ≤
      (23 : ℝ) ^ P.card * 3 ^ (S.card - 3 * P.card) := by
  sorry

end
end TripletMinChallenge
