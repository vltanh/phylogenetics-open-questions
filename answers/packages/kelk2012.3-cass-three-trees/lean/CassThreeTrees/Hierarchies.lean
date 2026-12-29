module

public import CassThreeTrees.Defs
public import CassThreeTrees.Exhaustion

@[expose] public section
namespace CassThreeTrees

section

open Finset

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

private theorem shape_firstZero : hierarchyChecks 2 firstZero.later = true := by
  decide +kernel

private theorem shape_firstOne : hierarchyChecks 2 firstOne.later = true := by
  decide +kernel

private theorem shape_firstOneDeferred : hierarchyChecks 2 firstOneDeferred.later = true := by
  decide +kernel

private theorem shape_firstTwo : hierarchyChecks 2 firstTwo.later = true := by
  decide +kernel

private theorem shape_firstThree : hierarchyChecks 2 firstThree.later = true := by
  decide +kernel

private theorem shape_firstFour : hierarchyChecks 2 firstFour.later = true := by
  decide +kernel

private theorem shape_firstFive : hierarchyChecks 2 firstFive.later = true := by
  decide +kernel

private theorem shape_firstFiveDeferred : hierarchyChecks 2 firstFiveDeferred.later = true := by
  decide +kernel

private theorem shape_firstSix : hierarchyChecks 2 firstSix.later = true := by
  decide +kernel

private theorem shape_firstSeven : hierarchyChecks 2 firstSeven.later = true := by
  decide +kernel

private theorem shape_firstEight : hierarchyChecks 2 firstEight.later = true := by
  decide +kernel

theorem exact_hierarchies :
    ∀ k : Fin 4, hierarchyChecks k.val initial = true := by
  intro k
  have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
  rcases h with h|h|h|h
  · rw [h]
    decide +kernel
  · rw [h]
    decide +kernel
  · rw [h]
    decide +kernel
  rw [h,hierarchyChecks,first_branches]
  simp only [List.all_cons,List.all_nil,shape_firstZero,
    shape_firstOne,
    shape_firstOneDeferred,
    shape_firstTwo,
    shape_firstThree,
    shape_firstFour,
    shape_firstFive,
    shape_firstFiveDeferred,
    shape_firstSix,
    shape_firstSeven,
    shape_firstEight]
  decide +kernel

end

end CassThreeTrees
