import Mathlib

/-!
Oriented split systems: A and its complement represent the two orientations of
one unrooted split.  The erasure deck retains the identity of the deleted taxon.
The score interface supports the finite counting argument. The Multicut modules
construct it from an unrestricted minimum over finite sets of displayed cuts;
the low-score facts are proved rather than assumed in the concrete theorem.
-/
namespace MultistateParsimony

universe u v w
open Finset

variable {α : Type u} {β : Type v} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

abbrev SplitSystem (α : Type u) := Finset (Finset α)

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
structure ScoreInterface (S U : SplitSystem α) (γ : Type w) [DecidableEq γ] where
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

def binaryDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ A ∈ p.B, ((p.binaryScore A : ℤ) - 2)

def ternaryDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) : ℤ :=
  ∑ P ∈ p.C, ((p.ternaryScore P : ℤ) - 2)

/-- Difference for the alignment containing every labelled r-state score-two
character once. The binary sum uses both orientations, the ternary sum uses
unordered partitions; hence the explicit factor 2 before the ternary term. -/
def labelledDifference {S U : SplitSystem α} {γ : Type w} [DecidableEq γ]
    (p : ScoreInterface S U γ) (r : ℕ) : ℤ :=
  (r.choose 2 : ℤ) *
    (binaryDifference p + 2 * ((r : ℤ) - 2) * ternaryDifference p)

def ValidWitness (w : α × Finset α) : Prop :=
  w.1 ∉ w.2 ∧ 2 ≤ w.2.card ∧ 2 ≤ (univ \ insert w.1 w.2).card


def singletonPartition (w : α × Finset α) : Finset (Finset α) :=
  {{w.1}, w.2, univ \ insert w.1 w.2}

/-- Local score tables, extended by zero on objects that are not characters.
The generic representation theorem takes these low-score fields as premises.
`multicut_local_scores` constructs every field for the exact minimum-cut score. -/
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

def weightedExtensionDifference {β : Type v} [DecidableEq β]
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

/-- Structural conditions on the full oriented edge-split representation. -/
def TerminalComplete (S : SplitSystem α) : Prop :=
  ∀ x : α, ({x} : Finset α) ∈ S ∧ complement {x} ∈ S

def ComplementClosed (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, complement A ∈ S

def ProperSplits (S : SplitSystem α) : Prop :=
  ∀ A ∈ S, A.Nonempty ∧ (complement A).Nonempty

/-- Two taxa are separated by at least one of the selected edge splits. -/
def CutSeparates (C : SplitSystem α) (x y : α) : Prop :=
  ∃ D ∈ C, ¬ (x ∈ D ↔ y ∈ D)

/-- The selected edge splits separate every pair of distinct state blocks. -/
def CutCovers (C : SplitSystem α) (P : Finset (Finset α)) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, A ≠ B →
    ∀ x ∈ A, ∀ y ∈ B, CutSeparates C x y

def IsStatePartition (P : Finset (Finset α)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ x : α, ∃ A ∈ P, x ∈ A)

def ThreeStatePartition (P : Finset (Finset α)) : Prop :=
  IsStatePartition P ∧ P.card = 3

def binaryPartition (A : Finset α) : Finset (Finset α) :=
  {A, complement A}

def FeasibleCutSize (S : SplitSystem α) (P : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ C : SplitSystem α, C ⊆ S ∧ CutCovers C P ∧ C.card = k

/-- Exact minimum edge-multicut score. The default zero is unreachable for
valid state partitions on terminal-complete systems. No score is capped. -/
noncomputable def multicutScore (S : SplitSystem α) (P : Finset (Finset α)) : ℕ := by
  classical
  exact if h : ∃ k, FeasibleCutSize S P k then Nat.find h else 0

noncomputable def binaryMulticutScore (S : SplitSystem α) (A : Finset α) : ℕ :=
  multicutScore S (binaryPartition A)

/-- Invalid ternary partitions receive zero, as in the paper's score table. -/
noncomputable def ternaryMulticutScore (S : SplitSystem α)
    (P : Finset (Finset α)) : ℕ := by
  classical
  exact if ThreeStatePartition P then multicutScore S P else 0

def cutPattern (D E : Finset α) (x : α) : Bool × Bool :=
  (decide (x ∈ D), decide (x ∈ E))

/-- The complete score-two labelled difference, using exact minimum cuts for
both generating and competing split systems. -/
noncomputable def multicutLabelledDifference (S U : SplitSystem α) (r : ℕ) : ℤ := by
  classical
  exact (r.choose 2 : ℤ) *
    ((∑ A ∈ (univ : Finset (Finset α)).filter (fun A => binaryMulticutScore S A = 2),
        ((binaryMulticutScore U A : ℤ) - 2)) +
      2 * ((r : ℤ) - 2) *
        (∑ P ∈ (univ : Finset (Finset (Finset α))).filter
          (fun P => ternaryMulticutScore S P = 2),
          ((ternaryMulticutScore U P : ℤ) - 2)))


end MultistateParsimony
