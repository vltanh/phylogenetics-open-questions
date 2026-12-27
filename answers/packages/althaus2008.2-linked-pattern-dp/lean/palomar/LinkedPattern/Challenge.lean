module

public import LinkedPattern.Method

set_option autoImplicit false

@[expose] public section

namespace LinkedPatternChallenge

open LinkedPattern
open Finset
open scoped BigOperators Classical

theorem discardConstants (alpha : ℚ) (hα : 0 ≤ alpha) (costs : List (ℕ × ℕ)) :
    let kept := costs.filter (fun pair => decide (pair ≠ (0, 0)))
    ∃ v, IsLeast (lengthCosts (linkedScore alpha costs) costs.length) v ∧
      IsLeast (lengthCosts (linkedScore alpha kept) kept.length) v := by
  sorry

theorem constantRunParents (alpha : ℚ) (hα : 0 ≤ alpha)
    (runs : List ((ℕ × ℕ) × ℕ)) (hw : ∀ run ∈ runs, 0 < run.2) :
    let expanded := runs.flatMap (fun run => List.replicate run.2 run.1)
    ∃ v, IsLeast (lengthCosts (linkedScore alpha expanded) expanded.length) v ∧
      IsLeast (lengthCosts (runScore alpha runs) runs.length) v := by
  sorry

theorem tagDistanceTest {X : Type*} [DecidableEq X] (t : LinkedPattern.Tree (X ⊕ Bool))
    (huniq : (tips t).Nodup) (hfirst : Sum.inr false ∈ tips t)
    (hsecond : Sum.inr true ∈ tips t) :
    tagSummary t = .legalPair ↔ 4 ≤ tagDistance t := by
  sorry

theorem fourCopies {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hn : 4 ≤ taxa.card) (hα : 0 ≤ alpha) (hsub : retained ⊆ taxa)
    (hcap : ∀ row : List A, classSize retained columns row = min 4 (classSize taxa columns row)) :
    ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
      IsLeast (feasibleScores retained columns alpha) v := by
  sorry

theorem fitchEdge {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (allowed : X → Finset A) (t : LinkedPattern.Tree X) (parent : A)
    (hallowed : ∀ x ∈ tips t, (allowed x).Nonempty) :
    rootValue allowed t = (fitch allowed t).2 ∧
      edgeValue allowed t parent =
        (fitch allowed t).2 + (if parent ∈ (fitch allowed t).1 then 0 else 1) := by
  sorry

theorem dummyReduction {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (network : Network X) (taxa : Finset X) (column : X → A) (parent : Bool)
    (hvalid : network.admissible taxa) :
    let red := fitch (fun x => {column x}) network.recombinant
    displayCost network column parent =
      red.2 + rootValue (augmentedStates column red.1 parent) network.backbone := by
  sorry

theorem profileReplacement {A : Type*} [DecidableEq A] (first second : List (Finset A))
    (weights : List ℕ) (parents : List A) (low high : ℕ)
    (hsame : first = second) (hbase : low ≤ high) :
    low + contextCost first weights parents ≤ high + contextCost second weights parents := by
  sorry

theorem completeTaggedSearch {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A]
    [DecidableEq A] (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) :
    feasibleScores taxa columns alpha = taggedScores taxa columns alpha := by
  sorry

theorem treeSeed {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (t : LinkedPattern.Tree X) (size : 4 ≤ (tips t).length) (nd : (tips t).Nodup) :
    ∃ n : Network X, n.admissible (tips t).toFinset ∧
      ∀ col : X → A, displayCost n col false = rootValue (fun x => {col x}) t := by
  sorry

theorem deleteTaxa {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (hsub : retained ⊆ taxa) (hsize : 4 ≤ retained.card)
    (N : Network X) (h : N.admissible taxa) :
    ∃ (M : Network X) (f : Bool → Bool), M.admissible retained ∧
      ∀ (col : X → A) (k : Bool), displayCost M col (f k) ≤ displayCost N col k := by
  sorry

theorem rowKernel {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hsub : retained ⊆ taxa) (hsize : 4 ≤ retained.card) (hα : 0 ≤ alpha)
    (cov : ∀ y ∈ taxa, ∃ x ∈ retained, rowOf columns x = rowOf columns y) :
    feasibleScores retained columns alpha ⊆ feasibleScores taxa columns alpha ∧
      ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
        IsLeast (feasibleScores retained columns alpha) v := by
  sorry

theorem patternCost {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (N : Network X) (col : X → A) (k : Bool) (s : Equiv.Perm A) (a : A) :
    displayCost N (s ∘ col) k = displayCost N col k ∧ displayCost N (fun _ => a) k = 0 := by
  sorry

theorem mismatchBit {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (N : Network X) (taxa : Finset X) (h : N.admissible taxa) (k : Bool) :
    ∃ B : LinkedPattern.Tree (X ⊕ Bool), (tips N.backbone).Perm (.inr k :: tips B) ∧
      ∀ col : X → A, displayCost N col k = baseline N col + delta N col k ∧
        delta N col k ≤ 1 ∧
        delta N col k = if
          ((fitch (fun x => {col x}) N.recombinant).1 ∩ (fitch (freeTag col) B).1).Nonempty
        then 0 else 1 := by
  sorry

theorem blockMinimum (alpha : ℚ) (hα : 0 ≤ alpha) (B : List Block) :
    IsLeast (lengthCosts (linkedScore alpha (blocksList B)) (blocksList B).length) (scan alpha B) := by
  sorry

theorem acceleratedScore {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) (hα : 0 ≤ alpha)
    (N : Network X) (h : N.admissible taxa) (B : List Block)
    (e : blocksList B = strip N columns) :
    IsLeast (lengthCosts (networkScore alpha columns N) columns.length)
      (((columns.map (baseline N)).sum : ℚ) + scan alpha B) := by
  sorry

theorem spliceProfiles {I Y A : Type*} [DecidableEq A] (F : Probe I Y A) (C : List I)
    (mark : Y → TagSummary) (a b d e : LinkedPattern.Tree Y)
    (x : Preferred F C mark a d) (y : Preferred F C mark b e) :
    Preferred F C mark (.fork a b) (.fork d e) := by
  sorry

theorem bestProfile {I Y A : Type*} [DecidableEq A] (F : Probe I Y A) (C : List I)
    (mark : Y → TagSummary) (t : LinkedPattern.Tree Y) :
    ∃ s, Selected F C mark s ∧ Preferred F C mark s t := by
  sorry

theorem sharedSearch {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (N : Network X) (h : N.admissible taxa) :
    ∃ M : Network X, M.admissible taxa ∧ finalist columns M ∧
      ∀ (alpha : ℚ) (p : List Bool), p.length = columns.length →
        networkScore alpha columns M p ≤ networkScore alpha columns N p := by
  sorry

theorem exactKernelSearch {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) (hn : 4 ≤ taxa.card)
    (hα : 0 ≤ alpha) :
    ∃ retained ⊆ taxa, retained.card = max 4 (taxa.image (rowOf columns)).card ∧
      (∀ y ∈ taxa, ∃ x ∈ retained, rowOf columns x = rowOf columns y) ∧
      ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
        IsLeast (selectedScores retained columns alpha) v := by
  sorry

theorem greedyTree {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (x : X) (hx : x ∈ taxa) :
    (∃ d, Prim columns taxa {x} d) ∧
      ∀ d, Prim columns taxa {x} d →
        ∃ t, (tips t).Nodup ∧ (tips t).toFinset = taxa ∧
          (columns.map (fun col => rootValue (fun y => {col y}) t)).sum ≤ d := by
  sorry

theorem tourLowerBound {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (x : X) (hx : x ∈ taxa)
    (d : ℕ) (g : Prim columns taxa {x} d)
    (N : Network X) (h : N.admissible taxa) (p : List Bool) (len : p.length = columns.length) :
    taxa.card * d ≤ 2 * (taxa.card - 1) * (columns.zipWith (displayCost N) p).sum := by
  sorry

theorem approximation {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hn : 4 ≤ taxa.card) (hα : 0 ≤ alpha) (x : X) (hx : x ∈ taxa)
    (d : ℕ) (g : Prim columns taxa {x} d) :
    ∃ N : Network X, N.admissible taxa ∧
      networkScore alpha columns N (List.replicate columns.length false) ≤ (d : ℚ) ∧
      ∀ v ∈ feasibleScores taxa columns alpha, (taxa.card : ℚ) * d ≤
        2 * ((taxa.card - 1 : ℕ) : ℚ) * v := by
  sorry

theorem refinement {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) (hα : 0 ≤ alpha)
    (x : X) (hx : x ∈ taxa) (d : ℕ) (g : Prim columns taxa {x} d)
    (w : ℚ) (hw : w ∈ feasibleScores taxa columns alpha) (budget : w ≤ (d : ℚ)) :
    ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧ v ≤ w ∧
      (taxa.card : ℚ) * w ≤ 2 * ((taxa.card - 1 : ℕ) : ℚ) * v := by
  sorry

theorem nestedProfiles {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (R : LinkedPattern.Tree X) (B : LinkedPattern.Tree (X ⊕ Bool)) (nd : (tips B).Nodup) (col : X → A) (i j : Bool) :
    let P := fun k => fitch (blueProbe R col (some k)) B
    (P j).2 ≤ (P i).2 + 1 ∧ ((P i).2 < (P j).2 → (P i).1 ⊆ (P j).1) := by
  sorry

theorem restrictParents {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (hsub : retained ⊆ taxa) (hsize : 4 ≤ retained.card)
    (N : Network X) (h : N.admissible taxa) :
    ∃ (M : Network X) (f : Bool → Bool), M.admissible retained ∧
      (f = id ∨ f = fun _ => false) ∧
      ∀ (col : X → A) (k : Bool), displayCost M col (f k) ≤ displayCost N col k := by
  sorry

theorem reducedApproximation {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hsub : retained ⊆ taxa) (hsize : 4 ≤ retained.card) (hα : 0 ≤ alpha)
    (cov : ∀ y ∈ taxa, ∃ x ∈ retained, rowOf columns x = rowOf columns y)
    (x : X) (hx : x ∈ retained) (d : ℕ) (g : Prim columns retained {x} d) :
    (∃ w ∈ feasibleScores retained columns alpha, w ≤ (d : ℚ)) ∧
    ∀ w ∈ feasibleScores retained columns alpha, w ≤ (d : ℚ) →
      w ∈ feasibleScores taxa columns alpha ∧
      ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧ v ≤ w ∧
        (retained.card : ℚ) * w ≤ (retained.card : ℚ) * d ∧
        (retained.card : ℚ) * d ≤ 2 * ((retained.card - 1 : ℕ) : ℚ) * v := by
  sorry

end LinkedPatternChallenge
