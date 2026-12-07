module

public import AnchorCuts.Main

public section

set_option autoImplicit false

open scoped BigOperators
open AnchorCuts

namespace AnchorCutsChallenge

noncomputable section

theorem eraseProjectedReset (s oLeft oRight eLeft eRight : ℤ) (p q : PairMask)
    (hLeft : 0 ≤ oLeft) (hRight : 0 ≤ oRight) :
    pairCharge s oLeft oRight eLeft eRight p q ≤
      pairCharge s oLeft oRight eLeft eRight p (false, false) +
        pairCharge s oLeft oRight eLeft eRight (false, false) q := by
  exact AnchorCuts.eraseProjectedReset s oLeft oRight eLeft eRight p q hLeft hRight

theorem eraseAllProjectedResets (oLeft oRight eLeft eRight : ℤ)
    (hLeft : 0 ≤ oLeft) (hRight : 0 ≤ oRight)
    (columns : List (PairMask × ℤ)) (previous : PairMask) :
    pairPathCost oLeft oRight eLeft eRight previous
      (columns.filter (fun column => decide (column.1 ≠ (false, false)))) ≤
      pairPathCost oLeft oRight eLeft eRight previous columns := by
  exact AnchorCuts.eraseAllProjectedResets oLeft oRight eLeft eRight hLeft hRight columns previous

theorem conditionedPairSum {n : ℕ} {G : Type*} [DecidableEq G]
    (opt avoid require native : Costs n) (group : Fin n → G)
    (h : ∀ ij ∈ pairs n, opt ij +
      (if group ij.1 = group ij.2 then require ij else avoid ij) ≤ native ij) :
    (pairs n).sum opt + partitionCost avoid require group Finset.univ ≤
      (pairs n).sum native := by
  exact AnchorCuts.conditionedPairSum opt avoid require native group h

theorem cutLowerBoundsPartition {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (bound : ℤ)
    (hAvoid : ∀ ij ∈ pairs n, 0 ≤ avoid ij)
    (hRequire : ∀ ij ∈ pairs n, 0 ≤ require ij)
    (hGroup : Nontrivial group) (hCut : CutLower avoid bound) :
    bound ≤ partitionCost avoid require group Finset.univ := by
  exact AnchorCuts.cutLowerBoundsPartition avoid require group bound hAvoid hRequire hGroup hCut

theorem strictAnchorForcing {A : Type*} (cost : A → ℤ) (realizes : A → Prop)
    (opt incumbent : A) (pairBaseline outsideLoss : ℤ)
    (hOpt : cost opt ≤ cost incumbent)
    (hOutside : ∀ a, ¬ realizes a → pairBaseline + outsideLoss ≤ cost a)
    (hStrict : cost incumbent - pairBaseline < outsideLoss) : realizes opt := by
  exact AnchorCuts.strictAnchorForcing cost realizes opt incumbent pairBaseline outsideLoss hOpt hOutside hStrict

theorem partitionBlockRecurrence {n : ℕ} {G : Type*} [DecidableEq G]
    (avoid require : Costs n) (group : Fin n → G) (S T : Finset (Fin n))
    (hSubset : T ⊆ S)
    (hSame : ∀ i ∈ T, ∀ j ∈ T, group i = group j)
    (hDifferent : ∀ i ∈ T, ∀ j ∈ S \ T, group i ≠ group j) :
    partitionCost avoid require group S =
      internalCost require T + internalCost avoid S - internalCost avoid T -
        internalCost avoid (S \ T) + partitionCost avoid require group (S \ T) := by
  exact AnchorCuts.partitionBlockRecurrence avoid require group S T hSubset hSame hDifferent

theorem differentPartnerMinimum {L : Type*} [DecidableEq L] (cost : L → ℤ)
    (best second forbidden : L) (hne : best ≠ second)
    (hBest : ∀ label, cost best ≤ cost label)
    (hSecond : ∀ label, label ≠ best → cost second ≤ cost label) :
    IsLeast (cost '' {label : L | label ≠ forbidden})
      (if best = forbidden then cost second else cost best) := by
  exact AnchorCuts.differentPartnerMinimum cost best second forbidden hne hBest hSecond

theorem allRowAnchorScoreSplit {n : ℕ} (opening extension : Costs n)
    (left right : List (Column n)) (anchor : Column n)
    (hFull : ∀ i, anchor.active i = true) :
    pathCost opening extension (fun _ => false) (left ++ (anchor :: right)) =
      pathCost opening extension (fun _ => false) left +
      (pairs n).sum anchor.substitution + pathCost opening extension (fun _ => false) right := by
  exact AnchorCuts.allRowAnchorScoreSplit opening extension left right anchor hFull

theorem independentBlockOptima {X : Type*} [Fintype X] {A : X → Type*}
    (cost : ∀ i, A i → ℤ) (chosen : ∀ i, A i)
    (hMin : ∀ i a, cost i (chosen i) ≤ cost i a) :
    ∀ alternatives : ∀ i, A i,
      (∑ i, cost i (chosen i)) ≤ ∑ i, cost i (alternatives i) := by
  exact AnchorCuts.independentBlockOptima (X := X) cost chosen hMin

theorem singletonStrictWitness :
    IsLeast {value : ℤ | ∃ group : Fin 4 → Bool, Nontrivial group ∧
      value = partitionCost singletonAvoid (fun _ => 0) group Finset.univ} 3 ∧
    IsLeast {value : ℤ | ∃ group : Fin 4 → Fin 4, Nontrivial group ∧
      value = partitionCost singletonAvoid singletonRequire group Finset.univ} 7 := by
  exact AnchorCuts.singletonStrictWitness

end

end AnchorCutsChallenge
