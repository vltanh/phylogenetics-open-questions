import LinkedPattern.Main

set_option autoImplicit false

namespace LinkedPatternChallenge

open LinkedPattern

noncomputable section

/-- Lemma 1, deleting arbitrary constant-cost-zero columns preserves the minimum. -/
theorem discardConstants (alpha : ℚ) (hα : 0 ≤ alpha) (costs : List (ℕ × ℕ)) :
    let kept := costs.filter (fun pair => decide (pair ≠ (0, 0)))
    ∃ v, IsLeast (lengthCosts (linkedScore alpha costs) costs.length) v ∧
      IsLeast (lengthCosts (linkedScore alpha kept) kept.length) v := by
  apply LinkedPattern.discardConstants <;> assumption

/-- Lemma 1, every positive-weight run needs only one chosen parent. -/
theorem constantRunParents (alpha : ℚ) (hα : 0 ≤ alpha)
    (runs : List ((ℕ × ℕ) × ℕ)) (hw : ∀ run ∈ runs, 0 < run.2) :
    let expanded := runs.flatMap (fun run => List.replicate run.2 run.1)
    ∃ v, IsLeast (lengthCosts (linkedScore alpha expanded) expanded.length) v ∧
      IsLeast (lengthCosts (runScore alpha runs) runs.length) v := by
  apply LinkedPattern.constantRunParents <;> assumption

/-- Section 2, the root-distance flags test the path between the two tags. -/
theorem tagDistanceTest {X : Type*} [DecidableEq X] (t : LinkedPattern.Tree (X ⊕ Bool))
    (huniq : (tips t).Nodup) (hfirst : Sum.inr false ∈ tips t)
    (hsecond : Sum.inr true ∈ tips t) :
    tagSummary t = .legalPair ↔ 4 ≤ tagDistance t := by
  apply LinkedPattern.tagDistanceTest <;> assumption

/-- Lemma 2, any representatives satisfying the four-copy cap give the same optimum. -/
theorem fourCopies {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (taxa retained : Finset X) (columns : List (X → A)) (alpha : ℚ)
    (hn : 4 ≤ taxa.card) (hα : 0 ≤ alpha) (hsub : retained ⊆ taxa)
    (hcap : ∀ row : List A, classSize retained columns row = min 4 (classSize taxa columns row)) :
    ∃ v, IsLeast (feasibleScores taxa columns alpha) v ∧
      IsLeast (feasibleScores retained columns alpha) v := by
  apply LinkedPattern.fourCopies <;> assumption

/-- Section 3, a minimizing root set and baseline determine the full edge message. -/
theorem fitchEdge {X A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (allowed : X → Finset A) (t : LinkedPattern.Tree X) (parent : A)
    (hallowed : ∀ x ∈ tips t, (allowed x).Nonempty) :
    rootValue allowed t = (fitch allowed t).2 ∧
      edgeValue allowed t parent =
        (fitch allowed t).2 + (if parent ∈ (fitch allowed t).1 then 0 else 1) := by
  apply LinkedPattern.fitchEdge <;> assumption

/-- Section 3, the active tip replaces the full recombinant root message. -/
theorem dummyReduction {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A] [DecidableEq A]
    (network : Network X) (taxa : Finset X) (column : X → A) (parent : Bool)
    (hvalid : network.admissible taxa) :
    let red := fitch (fun x => {column x}) network.recombinant
    displayCost network column parent =
      red.2 + rootValue (augmentedStates column red.1 parent) network.backbone := by
  apply LinkedPattern.dummyReduction <;> assumption

/-- Section 3, a smaller baseline at the same vector can replace it in any fixed context. -/
theorem profileReplacement {A : Type*} [DecidableEq A] (first second : List (Finset A))
    (weights : List ℕ) (parents : List A) (low high : ℕ)
    (hsame : first = second) (hbase : low ≤ high) :
    low + contextCost first weights parents ≤ high + contextCost second weights parents := by
  apply LinkedPattern.profileReplacement <;> assumption

/-- Theorem 1, the complete search in the tagged representation has identical scores. -/
theorem completeTaggedSearch {X A : Type*} [DecidableEq X] [Fintype A] [Nonempty A]
    [DecidableEq A] (taxa : Finset X) (columns : List (X → A)) (alpha : ℚ) :
    feasibleScores taxa columns alpha = taggedScores taxa columns alpha := by
  apply LinkedPattern.completeTaggedSearch <;> assumption

end
end LinkedPatternChallenge
