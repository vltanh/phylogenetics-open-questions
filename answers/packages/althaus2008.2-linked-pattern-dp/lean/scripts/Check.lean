import LinkedPattern.Solution

set_option autoImplicit false

namespace LinkedPattern

noncomputable section

example (alpha : ℚ) (hα : 0 ≤ alpha) (costs : List (ℕ × ℕ)) :
    let kept := costs.filter (fun pair => decide (pair ≠ (0, 0)))
    ∃ v, IsLeast (lengthCosts (linkedScore alpha costs) costs.length) v ∧
      IsLeast (lengthCosts (linkedScore alpha kept) kept.length) v := by
  exact LinkedPatternChallenge.discardConstants alpha hα costs

example (alpha : ℚ) (hα : 0 ≤ alpha)
    (runs : List ((ℕ × ℕ) × ℕ)) (hw : ∀ run ∈ runs, 0 < run.2) :
    let expanded := runs.flatMap (fun run => List.replicate run.2 run.1)
    ∃ v, IsLeast (lengthCosts (linkedScore alpha expanded) expanded.length) v ∧
      IsLeast (lengthCosts (runScore alpha runs) runs.length) v := by
  exact LinkedPatternChallenge.constantRunParents alpha hα runs hw

example {X : Type*} [DecidableEq X] (t : Tree (X ⊕ Bool))
    (huniq : (tips t).Nodup) (hfirst : Sum.inr false ∈ tips t)
    (hsecond : Sum.inr true ∈ tips t) :
    tagSummary t = .legalPair ↔ 4 ≤ tagDistance t := by
  exact LinkedPatternChallenge.tagDistanceTest t huniq hfirst hsecond

example {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hn : 4 ≤ taxa.card) (hα : 0 ≤ alpha) (hsub : retained ⊆ taxa)
    (hcap : ∀ row : List A, classSize retained columns row = min 4 (classSize taxa columns row)) :
    ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
      IsLeast (feasibleScores retained columns alpha) v := by
  exact LinkedPatternChallenge.fourCopies taxa retained columns alpha hn hα hsub hcap

example {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (allowed : X → Finset A) (t : Tree X) (parent : A)
    (hallowed : ∀ x ∈ tips t, (allowed x).Nonempty) :
    rootValue allowed t = (fitch allowed t).2 ∧
      edgeValue allowed t parent =
        (fitch allowed t).2 + (if parent ∈ (fitch allowed t).1 then 0 else 1) := by
  exact LinkedPatternChallenge.fitchEdge allowed t parent hallowed

example {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (network : Network X) (taxa : Finset X) (column : X → A) (parent : Bool)
    (hvalid : network.admissible taxa) :
    let red := fitch (fun x => {column x}) network.recombinant
    displayCost network column parent =
      red.2 + rootValue (augmentedStates column red.1 parent) network.backbone := by
  exact LinkedPatternChallenge.dummyReduction network taxa column parent hvalid

example {A : Type*} [DecidableEq A] (first second : List (Finset A))
    (weights : List ℕ) (parents : List A) (low high : ℕ)
    (hsame : first = second) (hbase : low ≤ high) :
    low + contextCost first weights parents ≤ high + contextCost second weights parents := by
  exact LinkedPatternChallenge.profileReplacement first second weights parents low high hsame hbase

example {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A]
    [DecidableEq A] (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) :
    feasibleScores taxa columns alpha = taggedScores taxa columns alpha := by
  exact LinkedPatternChallenge.completeTaggedSearch taxa columns alpha

end
end LinkedPattern
