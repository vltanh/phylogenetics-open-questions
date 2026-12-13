import Mathlib

set_option autoImplicit false

namespace LinkedPatternChallenge

noncomputable section

inductive Tree (X : Type*) where
  | tip : X → Tree X
  | fork : Tree X → Tree X → Tree X

def tips {X : Type*} : Tree X → List X
  | .tip x => [x]
  | .fork l r => tips l ++ tips r

def tipPath {X : Type*} [DecidableEq X] (x : X) : Tree X → Option (List Bool)
  | .tip y => if x = y then some [] else none
  | .fork l r =>
      match tipPath x l with
      | some path => some (false :: path)
      | none => (tipPath x r).map (true :: ·)

def commonPrefix : List Bool → List Bool → ℕ
  | a :: as, b :: bs => if a = b then 1 + commonPrefix as bs else 0
  | _, _ => 0

def tagDistance {X : Type*} [DecidableEq X] (t : Tree (X ⊕ Bool)) : ℕ :=
  match tipPath (.inr false) t, tipPath (.inr true) t with
  | some a, some b => a.length + b.length - 2 * commonPrefix a b
  | _, _ => 0

def offTagPath {X : Type*} (t : Tree (X ⊕ Bool)) : Prop :=
  match t with
  | .tip _ => False
  | .fork l r =>
      (∀ label ∈ tips l, ∃ x, label = .inl x) ∨
      (∀ label ∈ tips r, ∃ x, label = .inl x)

inductive TagSummary where
  | absent
  | single : Bool → ℕ → TagSummary
  | legalPair
  | invalid
  deriving DecidableEq

def raiseTag : TagSummary → TagSummary
  | .single p d => .single p (min 4 (d + 1))
  | rest => rest

def mergeTags : TagSummary → TagSummary → TagSummary
  | .invalid, _ | _, .invalid => .invalid
  | .absent, b => raiseTag b
  | a, .absent => raiseTag a
  | .single a u, .single b v =>
      if a ≠ b ∧ 4 ≤ u + v + 2 then .legalPair else .invalid
  | _, _ => .invalid

def tagSummary {X : Type*} : Tree (X ⊕ Bool) → TagSummary
  | .tip (.inl _) => .absent
  | .tip (.inr b) => .single b 0
  | .fork l r => mergeTags (tagSummary l) (tagSummary r)

def costChange {A : Type*} [DecidableEq A] (a b : A) : ℕ := if a = b then 0 else 1

def edgeValue {X A : Type*} [Fintype A] [DecidableEq A]
    (allowed : X → Finset A) : Tree X → A → ℕ
  | .tip x, parent => if parent ∈ allowed x then 0 else 1
  | .fork l r, parent => sInf {v | ∃ a : A,
      v = costChange parent a + edgeValue allowed l a + edgeValue allowed r a}

def rootValue {X A : Type*} [Fintype A] [DecidableEq A]
    (allowed : X → Finset A) : Tree X → ℕ
  | .tip _ => 0
  | .fork l r => sInf {v | ∃ a : A, v = edgeValue allowed l a + edgeValue allowed r a}

def fitch {X A : Type*} [DecidableEq A] (allowed : X → Finset A) : Tree X → Finset A × ℕ
  | .tip x => (allowed x, 0)
  | .fork l r =>
      let (a, u) := fitch allowed l
      let (b, v) := fitch allowed r
      if (a ∩ b).Nonempty then (a ∩ b, u + v) else (a ∪ b, u + v + 1)

def joined {X : Type*} : Option (Tree X) → Option (Tree X) → Option (Tree X)
  | some l, some r => some (.fork l r)
  | none, r => r
  | l, none => l

def display {X : Type*} (recombinant : Tree X) (parent : Bool) :
    Tree (X ⊕ Bool) → Option (Tree X)
  | .tip (.inl x) => some (.tip x)
  | .tip (.inr k) => if k = parent then some recombinant else none
  | .fork l r => joined (display recombinant parent l) (display recombinant parent r)

def augmentedStates {X A : Type*} [Fintype A] (column : X → A)
    (states : Finset A) (parent : Bool) : X ⊕ Bool → Finset A
  | .inl x => {column x}
  | .inr k => if k = parent then states else Finset.univ

structure Network (X : Type*) where
  recombinant : Tree X
  backbone : Tree (X ⊕ Bool)

def backboneTips {X : Type*} (t : Tree (X ⊕ Bool)) : List X :=
  (tips t).filterMap (fun x => match x with | .inl a => some a | .inr _ => none)

def Network.admissible {X : Type*} [DecidableEq X] (network : Network X)
    (taxa : Finset X) : Prop :=
  let backbone := backboneTips network.backbone
  let labels := tips network.recombinant ++ backbone
  (tips network.backbone).Nodup ∧
    Sum.inr false ∈ tips network.backbone ∧ Sum.inr true ∈ tips network.backbone ∧
    offTagPath network.backbone ∧ 4 ≤ tagDistance network.backbone ∧
    3 ≤ backbone.length ∧ labels.Nodup ∧ labels.toFinset = taxa

def displayCost {X A : Type*} [Fintype A] [DecidableEq A]
    (network : Network X) (column : X → A) (parent : Bool) : ℕ :=
  match display network.recombinant parent network.backbone with
  | some t => rootValue (fun x => {column x}) t
  | none => 0

def switches : List Bool → ℕ
  | a :: b :: rest => (if a = b then 0 else 1) + switches (b :: rest)
  | _ => 0

def switchTerm (alpha : ℚ) (parents : List Bool) : ℚ := alpha * (switches parents : ℚ)

def networkScore {X A : Type*} [Fintype A] [DecidableEq A] (alpha : ℚ)
    (columns : List (X → A)) (network : Network X) (parents : List Bool) : ℚ :=
  ((List.zipWith (displayCost network) columns parents).sum : ℚ) + switchTerm alpha parents

def feasibleScores {X A : Type*} [DecidableEq X] [Fintype A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) : Set ℚ :=
  {v | ∃ n : Network X, ∃ parents : List Bool,
    n.admissible taxa ∧ parents.length = columns.length ∧ v = networkScore alpha columns n parents}

def taggedSite {X A : Type*} [Fintype A] [DecidableEq A]
    (network : Network X) (column : X → A) (parent : Bool) : ℕ :=
  let red := fitch (fun x => {column x}) network.recombinant
  red.2 + rootValue (augmentedStates column red.1 parent) network.backbone

def taggedScores {X A : Type*} [DecidableEq X] [Fintype A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) : Set ℚ :=
  {v | ∃ n : Network X, ∃ parents : List Bool,
    n.admissible taxa ∧ parents.length = columns.length ∧
    v = ((List.zipWith (taggedSite n) columns parents).sum : ℚ) + switchTerm alpha parents}

def rowOf {X A : Type*} (columns : List (X → A)) (x : X) : List A :=
  columns.map (fun column => column x)

def classSize {X A : Type*} [DecidableEq A] (taxa : Finset X)
    (columns : List (X → A)) (row : List A) : ℕ :=
  (taxa.filter (fun x => rowOf columns x = row)).card

def byParent (costs : ℕ × ℕ) (parent : Bool) : ℕ :=
  if parent then costs.2 else costs.1

def linkedScore (alpha : ℚ) (costs : List (ℕ × ℕ)) (parents : List Bool) : ℚ :=
  ((List.zipWith byParent costs parents).sum : ℚ) + switchTerm alpha parents

def runScore (alpha : ℚ) (runs : List ((ℕ × ℕ) × ℕ)) (parents : List Bool) : ℚ :=
  ((List.zipWith (fun run p => run.2 * byParent run.1 p) runs parents).sum : ℚ) +
    switchTerm alpha parents

def lengthCosts {I : Type*} (f : List I → ℚ) (length : ℕ) : Set ℚ :=
  {v | ∃ history : List I, history.length = length ∧ v = f history}

def contextCost {A : Type*} [DecidableEq A] (states : List (Finset A))
    (weights : List ℕ) (parents : List A) : ℕ :=
  (List.zipWith (fun pair parent => if parent ∈ pair.1 then 0 else pair.2)
    (states.zip weights) parents).sum

end


/-- Lemma 1, deleting arbitrary constant-cost-zero columns preserves the minimum. -/
theorem discardConstants (alpha : ℚ) (hα : 0 ≤ alpha) (costs : List (ℕ × ℕ)) :
    let kept := costs.filter (fun pair => decide (pair ≠ (0, 0)))
    ∃ v, IsLeast (lengthCosts (linkedScore alpha costs) costs.length) v ∧
      IsLeast (lengthCosts (linkedScore alpha kept) kept.length) v := by
  sorry

/-- Lemma 1, every positive-weight run needs only one chosen parent. -/
theorem constantRunParents (alpha : ℚ) (hα : 0 ≤ alpha)
    (runs : List ((ℕ × ℕ) × ℕ)) (hw : ∀ run ∈ runs, 0 < run.2) :
    let expanded := runs.flatMap (fun run => List.replicate run.2 run.1)
    ∃ v, IsLeast (lengthCosts (linkedScore alpha expanded) expanded.length) v ∧
      IsLeast (lengthCosts (runScore alpha runs) runs.length) v := by
  sorry

/-- Section 2, the root-distance flags test the path between the two tags. -/
theorem tagDistanceTest {X : Type*} [DecidableEq X] (t : Tree (X ⊕ Bool))
    (huniq : (tips t).Nodup) (hfirst : Sum.inr false ∈ tips t)
    (hsecond : Sum.inr true ∈ tips t) :
    tagSummary t = .legalPair ↔ 4 ≤ tagDistance t := by
  sorry

/-- Lemma 2, any representatives satisfying the four-copy cap give the same optimum. -/
theorem fourCopies {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hn : 4 ≤ taxa.card) (hα : 0 ≤ alpha) (hsub : retained ⊆ taxa)
    (hcap : ∀ row : List A, classSize retained columns row = min 4 (classSize taxa columns row)) :
    ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
      IsLeast (feasibleScores retained columns alpha) v := by
  sorry

/-- Section 3, a minimizing root set and baseline determine the full edge message. -/
theorem fitchEdge {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (allowed : X → Finset A) (t : Tree X) (parent : A)
    (hallowed : ∀ x ∈ tips t, (allowed x).Nonempty) :
    rootValue allowed t = (fitch allowed t).2 ∧
      edgeValue allowed t parent =
        (fitch allowed t).2 + (if parent ∈ (fitch allowed t).1 then 0 else 1) := by
  sorry

/-- Section 3, the active tip replaces the full recombinant root message. -/
theorem dummyReduction {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (network : Network X) (taxa : Finset X) (column : X → A) (parent : Bool)
    (hvalid : network.admissible taxa) :
    let red := fitch (fun x => {column x}) network.recombinant
    displayCost network column parent =
      red.2 + rootValue (augmentedStates column red.1 parent) network.backbone := by
  sorry

/-- Section 3, a smaller baseline at the same vector can replace it in any fixed context. -/
theorem profileReplacement {A : Type*} [DecidableEq A] (first second : List (Finset A))
    (weights : List ℕ) (parents : List A) (low high : ℕ)
    (hsame : first = second) (hbase : low ≤ high) :
    low + contextCost first weights parents ≤ high + contextCost second weights parents := by
  sorry

/-- Theorem 1, the complete search in the tagged representation has identical scores. -/
theorem completeTaggedSearch {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A]
    [DecidableEq A] (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) :
    feasibleScores taxa columns alpha = taggedScores taxa columns alpha := by
  sorry

end LinkedPatternChallenge
