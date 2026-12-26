module

public import LocalJoins.Main

@[expose] public section

namespace LocalJoinsChallenge

open LocalJoins
open scoped BigOperators

theorem oneJoinReachability {V : Type*} (old : Arc V) (tail head a b : V)
    (hDifferent : ¬ WeakReach old tail head) :
    StrictReach (addArc old tail head) a b ↔
      StrictReach old a b ∨ (Reach old a tail ∧ Reach old head b) := by
  exact LocalJoins.oneJoinReachability old tail head a b hDifferent

theorem singleJoinOrder {V R : Type*} (cols : Columns V R) (old : Arc V)
    (tail head : V) (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (hDifferent : ¬ WeakReach old tail head) :
    (Acyclic (addArc old tail head) ∧ Ordered cols (addArc old tail head)) ↔
      CrossOK cols old tail head := by
  exact LocalJoins.singleJoinOrder cols old tail head hOrder hAcyclic hDifferent

theorem mergeOrder {V R : Type*} [DecidableEq V] (cols : Columns V R)
    (old : Arc V) (u v : V) (hUnequal : u ≠ v)
    (hOrder : Ordered cols old) (hAcyclic : Acyclic old)
    (huv : ¬ StrictReach old u v) (hvu : ¬ StrictReach old v u)
    (hRows : ∀ r i j, cols u r i → cols v r j → False) :
    (Acyclic (collapsedArc old u v) ∧
      Ordered (collapsedCols cols u v) (collapsedArc old u v)) ↔
    (CrossOK cols old u v ∧ CrossOK cols old v u) := by
  exact LocalJoins.mergeOrder cols old u v hUnequal hOrder hAcyclic huv hvu hRows

theorem forestPrefixJoins {V K : Type*} (old : Arc V) (comp : V → K)
    (S T : Set (V × V)) (e : V × V)
    (hOld : ∀ a b, old a b → comp a = comp b)
    (hForest : ForestConnectors comp S) (hSubset : T ⊆ S)
    (he : e ∈ S) (hFresh : e ∉ T) :
    ¬ WeakReach (extend old T) e.1 e.2 := by
  exact LocalJoins.forestPrefixJoins old comp S T e hOld hForest hSubset he hFresh

theorem forbiddenPaths {V R : Type*} (cols : Columns V R) (old : Arc V)
    (S : Set (V × V)) (hOld : Ordered cols old) (_hNew : Acyclic (extend old S)) :
    Ordered cols (extend old S) ↔
      ∀ route, route ≠ [] → (∀ e ∈ route, e ∈ S) → ¬ BadPath cols old route := by
  exact LocalJoins.forbiddenPaths cols old S hOld _hNew

theorem packingLowerBound {E I : Type*} [DecidableEq E] [Fintype E] [Fintype I]
    (paths : I → Finset E) (weight : E → ℚ) (mass : I → ℚ) (cut : Finset E)
    (_hWeight : ∀ e, 0 ≤ weight e) (hMass : ∀ i, 0 ≤ mass i)
    (hHits : ∀ i, ∃ e ∈ cut, e ∈ paths i)
    (hCapacity : ∀ e, (∑ i, if e ∈ paths i then mass i else 0) ≤ weight e) :
    (∑ i, mass i) ≤ ∑ e ∈ cut, weight e := by
  exact LocalJoins.packingLowerBound paths weight mass cut _hWeight hMass hHits hCapacity

theorem starAttachmentTruth {V C : Type*}
    (literals : C → Set (V × Bool)) (assignment : V → Bool) :
    (∃ chosen : C → V × Bool,
      (∀ c, chosen c ∈ literals c) ∧
      (∀ c, ¬ assignment (chosen c).1 = Bool.not (chosen c).2)) ↔
    ∀ c, ∃ p ∈ literals c, assignment p.1 = p.2 := by
  exact LocalJoins.starAttachmentTruth literals assignment

end LocalJoinsChallenge
