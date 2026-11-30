import Mathlib

namespace MultistateParsimonyChallenge

/-!
Oriented split systems: A and its complement represent the two orientations of
one unrooted split.  The erasure deck retains the identity of the deleted taxon.
The parsimony application in the paper uses the standard split and Fitch facts
through an explicit score interface; those facts are not hidden Lean axioms.
-/
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev SplitSystem (α : Type*) := Finset (Finset α)

def complement (A : Finset α) : Finset α := univ \ A

def Compatible (A B : Finset α) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B ∨ A ∪ B = univ

def PairwiseCompatible (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, Compatible A B

def Internal (A : Finset α) : Prop :=
  2 ≤ A.card ∧ 2 ≤ (complement A).card

def toggle (A : Finset α) (x : α) : Finset α :=
  if x ∈ A then A.erase x else insert x A

def repairs (S : SplitSystem α) (A : Finset α) : Finset α :=
  univ.filter (fun x => toggle A x ∈ S)

def deck (S : SplitSystem α) : Finset (α × Finset α) :=
  (univ.product S).image (fun p => (p.1, p.2.erase p.1))

def missing (S U : SplitSystem α) : SplitSystem α := U \ S

def witnesses (S U : SplitSystem α) : Finset (α × Finset α) :=
  deck U \ deck S

/-- The score interface states the *local* bounds used in the application.
`B` indexes oriented binary characters of score two on the source tree.
`C` indexes unordered three-block partitions of score two on the source tree.
The map from singleton witnesses to positive ternary partitions has fibers at most two.
Its validity and that of `binaryScore`/`ternaryScore` are classical parsimony
representation facts, explicitly listed in the paper and README.
-/
structure ScoreInterface (S U : SplitSystem α) (γ : Type*) [DecidableEq γ] where
  B : Finset (Finset α)
  C : Finset γ
  binaryScore : Finset α → ℕ
  ternaryScore : γ → ℕ
  binary_ge_one : ∀ A ∈ B, 1 ≤ binaryScore A
  binary_one_split : ∀ A ∈ B, binaryScore A = 1 → A ∈ missing S U
  ternary_ge_two : ∀ P ∈ C, 2 ≤ ternaryScore P
  witnessMap : α × Finset α → γ
  witness_mem : ∀ w ∈ witnesses U S, witnessMap w ∈ C
  witness_gain : ∀ w ∈ witnesses U S, 3 ≤ ternaryScore (witnessMap w)
  witness_fiber : ∀ P ∈ C,
    ((witnesses U S).filter (fun w => witnessMap w = P)).card ≤ 2

def binaryDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ A ∈ p.B, ((p.binaryScore A : ℤ) - 2)

def ternaryDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ P ∈ p.C, ((p.ternaryScore P : ℤ) - 2)

/-- Difference for the alignment containing every labelled r-state score-two
character once. The binary sum uses both orientations, the ternary sum uses
unordered partitions; hence the explicit factor 2 before the ternary term. -/
def labelledDifference {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    (binaryDifference p + 2 * ((r : ℤ) - 2) * ternaryDifference p)

def ValidWitness (w : α × Finset α) : Prop :=
  w.1 ∉ w.2 ∧ 2 ≤ w.2.card ∧ 2 ≤ (univ \ insert w.1 w.2).card


def singletonPartition (w : α × Finset α) : Finset (Finset α) :=
  {{w.1}, w.2, univ \ insert w.1 w.2}

/-- Actual score tables, extended by zero on objects that are not characters.
The fields are the precise low-score representation bridge, not global score
inequalities. They are explicit assumptions of the representation theorem. -/
structure LocalScores (S U : SplitSystem α) where
  sourceBinary : Finset α → ℕ
  targetBinary : Finset α → ℕ
  sourceTernary : Finset (Finset α) → ℕ
  targetTernary : Finset (Finset α) → ℕ
  source_binary_one : ∀ A, sourceBinary A = 1 ↔ A ∈ S
  target_binary_one : ∀ A, targetBinary A = 1 ↔ A ∈ U
  binary_nonconstant : ∀ A, sourceBinary A = 2 → 1 ≤ targetBinary A
  ternary_lower : ∀ P, sourceTernary P = 2 → 2 ≤ targetTernary P
  valid_witness : ∀ w ∈ witnesses U S, ValidWitness w
  source_singleton : ∀ w, ValidWitness w →
    (sourceTernary (singletonPartition w) = 2 ↔ w ∈ deck S)
  target_singleton : ∀ w, ValidWitness w →
    (targetTernary (singletonPartition w) = 2 ↔ w ∈ deck U)

def sourceBinaryColumns {S U : SplitSystem α} (s : LocalScores S U) :
    Finset (Finset α) := univ.filter (fun A => s.sourceBinary A = 2)

def sourceTernaryColumns {S U : SplitSystem α} (s : LocalScores S U) :
    Finset (Finset (Finset α)) := univ.filter (fun P => s.sourceTernary P = 2)

def localLabelledDifference {S U : SplitSystem α} (s : LocalScores S U)
    (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    ((∑ A ∈ sourceBinaryColumns s, ((s.targetBinary A : ℤ) - 2)) +
      2 * ((r : ℤ) - 2) *
        (∑ P ∈ sourceTernaryColumns s, ((s.targetTernary P : ℤ) - 2)))

def weightedExtensionDifference {β : Type*} [DecidableEq β]
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ) : ℝ :=
  ∑ i ∈ L, weight i * ((target i : ℝ) - (source i : ℝ))


def fiveCherries : Finset (Finset (Finset (Fin 5))) :=
  (((univ : Finset (Fin 5)).powersetCard 2).powersetCard 2).filter
    (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)


def fiveSystem (P : Finset (Finset (Fin 5))) : SplitSystem (Fin 5) :=
  let terminals := (univ : Finset (Fin 5)).image (fun x => ({x} : Finset (Fin 5)))
  terminals ∪ terminals.image complement ∪ P ∪ P.image complement


def mergeFitch (a b : Finset (Fin 3) × ℕ) : Finset (Fin 3) × ℕ :=
  if (a.1 ∩ b.1).Nonempty then (a.1 ∩ b.1,a.2+b.2)
  else (a.1 ∪ b.1,a.2+b.2+1)


def quartetScore (q : Fin 3) (f : Fin 4 → Fin 3) : ℕ :=
  let leaf := fun i : Fin 4 => (({f i} : Finset (Fin 3)),0)
  if q = 0 then
    (mergeFitch (mergeFitch (leaf 0) (leaf 1)) (mergeFitch (leaf 2) (leaf 3))).2
  else if q = 1 then
    (mergeFitch (mergeFitch (leaf 0) (leaf 2)) (mergeFitch (leaf 1) (leaf 3))).2
  else
    (mergeFitch (mergeFitch (leaf 0) (leaf 3)) (mergeFitch (leaf 1) (leaf 2))).2


def quartetBinary : Finset (Fin 4 → Fin 3) :=
  {![0,1,0,1], ![0,1,1,0]}


def quartetTernary : Finset (Fin 4 → Fin 3) :=
  {![0,0,1,2], ![0,1,0,2], ![0,1,2,0],
   ![0,1,1,2], ![0,1,2,1], ![0,1,2,2]}


def quartetGap (r : ℕ) (q : Fin 3) : ℤ :=
  (r.choose 2 : ℤ) * 2 *
      (∑ f ∈ quartetBinary, ((quartetScore q f : ℤ) - quartetScore 0 f)) +
  (r : ℤ) * ((r : ℤ)-1) * ((r : ℤ)-2) *
      (∑ f ∈ quartetTernary, ((quartetScore q f : ℤ) - quartetScore 0 f))

def quartetSourceSplit : Fin 4 → Fin 3 := ![0,0,1,1]

def quartetAtMostTwoGap (r : ℕ) (q : Fin 3) : ℤ :=
  quartetGap r q + 2 * (r.choose 2 : ℤ) *
    ((quartetScore q quartetSourceSplit : ℤ) - quartetScore 0 quartetSourceSplit)

theorem repaired_iff {S : SplitSystem α} {A : Finset α} (hA : A ∉ S) (x : α) :
    (x,A.erase x) ∈ deck S ↔ toggle A x ∈ S := by
  sorry

theorem at_most_three_repairs (S : SplitSystem α) (hS : PairwiseCompatible S)
    (A : Finset α) (hA : Internal A) (hn : 5 ≤ Fintype.card α) :
    (repairs S A).card ≤ 3 := by
  sorry

theorem singleton_partition_fiber_le_two
    (W : Finset (α × Finset α)) (valid : ∀ w ∈ W, ValidWitness w)
    (P : Finset (Finset α)) :
    (W.filter (fun w => singletonPartition w = P)).card ≤ 2 := by
  sorry

theorem split_deck_lower_bound (S U : SplitSystem α)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A) :
    (missing S U).card * (Fintype.card α - 3) ≤ 2 * (witnesses S U).card := by
  sorry

theorem witness_card_symmetry (S U : SplitSystem α)
    (h : (deck S).card = (deck U).card) :
    (witnesses S U).card = (witnesses U S).card := by
  sorry

theorem binary_loss_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    -((missing S U).card : ℤ) ≤ binaryDifference p := by
  sorry

theorem ternary_gain_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) :
    ((witnesses U S).card : ℤ) ≤ 2 * ternaryDifference p := by
  sorry

theorem score_gap_bound {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r) :
    (r.choose 2 : ℤ) *
      (((r : ℤ) - 2) * (witnesses U S).card - (missing S U).card) ≤
      labelledDifference p r := by
  sorry

theorem multistate_unique_six {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 6 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  sorry

theorem multistate_unique_four_states {S U : SplitSystem α} {γ : Type*}
    [DecidableEq γ] (p : ScoreInterface S U γ) (r : ℕ) (hr : 4 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card) :
    0 < labelledDifference p r := by
  sorry

theorem five_tree_count : fiveCherries.card = 15 := by
  sorry

theorem five_witness_certificate :
    ∀ P ∈ fiveCherries, ∀ Q ∈ fiveCherries,
      2 * (missing (fiveSystem P) (fiveSystem Q)).card ≤
        (witnesses (fiveSystem Q) (fiveSystem P)).card := by
  sorry

theorem five_split_and_deck_counts :
    ∀ P ∈ fiveCherries,
      (fiveSystem P).card = 14 ∧ (deck (fiveSystem P)).card = 60 := by
  sorry

theorem multistate_unique_five {γ : Type*} [DecidableEq γ]
    (P Q : Finset (Finset (Fin 5))) (hP : P ∈ fiveCherries) (hQ : Q ∈ fiveCherries)
    (p : ScoreInterface (fiveSystem P) (fiveSystem Q) γ)
    (hd : 0 < (missing (fiveSystem P) (fiveSystem Q)).card)
    (r : ℕ) (hr : 3 ≤ r) : 0 < labelledDifference p r := by
  sorry

theorem quartet_pattern_certificate :
    (∀ f ∈ quartetBinary, quartetScore 0 f = 2) ∧
    (∀ q : Fin 3, ∀ f ∈ quartetTernary, quartetScore q f = 2) ∧
    (∀ q : Fin 3, q ≠ 0 →
      (∑ f ∈ quartetBinary, ((quartetScore q f : ℤ) - quartetScore 0 f)) = -1) := by
  sorry

theorem quartet_exact_gap (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q = -2 * (r.choose 2 : ℤ) := by
  sorry

theorem quartet_strict_failure (r : ℕ) (hr : 2 ≤ r) (q : Fin 3) (hq : q ≠ 0) :
    quartetGap r q < 0 := by
  sorry

theorem quartet_low_score_certificate :
    quartetScore 0 quartetSourceSplit = 1 ∧
    ∀ q : Fin 3, q ≠ 0 → quartetScore q quartetSourceSplit = 2 := by
  sorry

theorem quartet_at_most_two_tie (r : ℕ) (q : Fin 3) (hq : q ≠ 0) :
    quartetAtMostTwoGap r q = 0 := by
  sorry

theorem canonical_interface_exists {S U : SplitSystem α} (s : LocalScores S U) :
    ∃ p : ScoreInterface S U (Finset (Finset α)),
      p.B = sourceBinaryColumns s ∧ p.C = sourceTernaryColumns s ∧
      p.binaryScore = s.targetBinary ∧ p.ternaryScore = s.targetTernary ∧
      p.witnessMap = singletonPartition := by
  sorry

theorem multistate_unique_all {S U : SplitSystem α} {γ : Type*} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < labelledDifference p r := by
  sorry

theorem multistate_recovery_local {S U : SplitSystem α}
    (s : LocalScores S U) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card) :
    0 < localLabelledDifference s r := by
  sorry

theorem low_score_additions_nonnegative {β : Type*} [DecidableEq β]
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 ≤ weightedExtensionDifference L weight source target := by
  sorry

theorem multistate_unique_with_additions {S U : SplitSystem α} {γ β : Type*}
    [DecidableEq γ] [DecidableEq β]
    (p : ScoreInterface S U γ) (r : ℕ) (hr : 3 ≤ r)
    (hS : PairwiseCompatible S) (hn : 5 ≤ Fintype.card α)
    (hi : ∀ A ∈ missing S U, Internal A)
    (hd : 0 < (missing S U).card)
    (hdeck : (deck S).card = (deck U).card)
    (hfive : Fintype.card α = 5 →
      2 * (missing S U).card ≤ (witnesses U S).card)
    (L : Finset β) (weight : β → ℝ) (source target : β → ℕ)
    (hw : ∀ i ∈ L, 0 ≤ weight i)
    (hs : ∀ i ∈ L, source i ≤ 1)
    (ht : ∀ i ∈ L, source i = 1 → 1 ≤ target i) :
    0 < (labelledDifference p r : ℝ) +
      weightedExtensionDifference L weight source target := by
  sorry

end MultistateParsimonyChallenge
