module

public import CassThreeTrees.RemoveOne
public import CassThreeTrees.RemoveFive

@[expose] public section
namespace CassThreeTrees

section

open Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem zero_fails :
    search flexible 0 initial = [] := by
  decide +kernel

theorem one_fails :
    search flexible 1 initial = [] := by
  decide +kernel

theorem two_fail :
    search flexible 2 initial = [] := by
  decide +kernel

def firstZero : Deletion := ⟨0,⟨[1,2,4,8,16,32,64,128],[3,15,12,240,144,96,31,5,13,29,224,113,241,14,48,112],false⟩⟩

theorem firstZero_fails :
    afterFirst firstZero = [] := by
  change (search flexible 2 initial).flatMap _ = []
  rw [two_fail, List.flatMap_nil]

def firstOneDeferred : Deletion := ⟨1,⟨[2,4,8,16,32,64,128],[2,14,12,240,144,96,30,4,28,224,112,48],true⟩⟩

theorem firstOneDeferred_fails :
    afterFirst firstOneDeferred = [] := by
  decide +kernel

def firstTwo : Deletion := ⟨2,⟨[128,64,32,16,8,4,1],[1,13,12,240,144,96,29,5,224,113,241,48,112],false⟩⟩

theorem firstTwo_fails :
    afterFirst firstTwo = [] := by
  decide +kernel

def firstThree : Deletion := ⟨4,⟨[128,64,32,16,8,2,1],[3,11,8,240,144,96,27,1,9,25,224,113,241,10,48,112],false⟩⟩

theorem firstThree_fails :
    afterFirst firstThree = [] := by
  decide +kernel

def firstFour : Deletion := ⟨8,⟨[128,64,32,16,4,2,1],[3,7,4,240,144,96,23,5,21,224,113,241,6,48,112],false⟩⟩

theorem firstFour_fails :
    afterFirst firstFour = [] := by
  decide +kernel

def firstFiveDeferred : Deletion := ⟨16,⟨[1,2,4,8,32,64,128],[3,15,12,224,128,96,5,13,97,225,14,32],true⟩⟩

theorem firstFiveDeferred_fails :
    afterFirst firstFiveDeferred = [] := by
  decide +kernel

def firstSix : Deletion := ⟨32,⟨[128,64,16,8,4,2,1],[3,15,12,208,144,64,31,5,13,29,192,81,209,14,16,80],false⟩⟩

theorem firstSix_fails :
    afterFirst firstSix = [] := by
  decide +kernel

def firstSeven : Deletion := ⟨64,⟨[128,32,16,8,4,2,1],[3,15,12,176,144,32,31,5,13,29,160,49,177,14,48],false⟩⟩

theorem firstSeven_fails :
    afterFirst firstSeven = [] := by
  decide +kernel

def firstEight : Deletion := ⟨128,⟨[64,32,16,8,4,2,1],[3,15,12,112,16,96,31,5,13,29,113,14,48],false⟩⟩

theorem firstEight_fails :
    afterFirst firstEight = [] := by
  decide +kernel

theorem first_branches :
    flexible 2 initial =
      [firstZero, firstOne, firstOneDeferred, firstTwo, firstThree, firstFour, firstFive, firstFiveDeferred, firstSix, firstSeven, firstEight] := by
  decide +kernel

theorem three_fail :
    search flexible 3 initial = [] := by
  rw [search, first_branches]
  change [firstZero, firstOne, firstOneDeferred, firstTwo, firstThree, firstFour, firstFive, firstFiveDeferred, firstSix, firstSeven, firstEight].flatMap afterFirst = []
  exact cons_nil firstZero_fails (
      cons_nil firstOne_fails (
      cons_nil firstOneDeferred_fails (
      cons_nil firstTwo_fails (
      cons_nil firstThree_fails (
      cons_nil firstFour_fails (
      cons_nil firstFive_fails (
      cons_nil firstFiveDeferred_fails (
      cons_nil firstSix_fails (
      cons_nil firstSeven_fails (
      cons_nil firstEight_fails (
      List.flatMap_nil)))))))))))

end

end CassThreeTrees
