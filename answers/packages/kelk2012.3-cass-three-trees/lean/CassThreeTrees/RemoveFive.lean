module

public import CassThreeTrees.SearchFacts

@[expose] public section
namespace CassThreeTrees

section

open Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def firstFive : Deletion := ⟨16,⟨[128,96,8,4,2,1],[3,15,12,224,128,96,5,13,97,225,14],false⟩⟩

def nextFiveZero : Deletion := ⟨0,⟨[128,96,8,4,2,1],[3,15,12,224,128,96,5,13,97,225,14],false⟩⟩

theorem nextFiveZero_fails :
    afterSecond firstFive nextFiveZero = [] := by
  decide +kernel

def nextFiveEight : Deletion := ⟨128,⟨[1,2,4,8,96],[3,15,12,96,5,13,97,14],false⟩⟩

theorem nextFiveEight_fails :
    afterSecond firstFive nextFiveEight = [] := by
  decide +kernel

def nextFiveGroup : Deletion := ⟨96,⟨[1,2,4,8,128],[3,15,12,128,5,13,1,129,14],false⟩⟩

theorem nextFiveGroup_fails :
    afterSecond firstFive nextFiveGroup = [] := by
  decide +kernel

def nextFiveFour : Deletion := ⟨8,⟨[1,2,4,96,128],[3,7,4,224,128,96,5,97,225,6],false⟩⟩

theorem nextFiveFour_fails :
    afterSecond firstFive nextFiveFour = [] := by
  decide +kernel

def nextFiveThree : Deletion := ⟨4,⟨[1,2,8,96,128],[3,11,8,224,128,96,1,9,97,225,10],false⟩⟩

theorem nextFiveThree_fails :
    afterSecond firstFive nextFiveThree = [] := by
  decide +kernel

def nextFiveTwo : Deletion := ⟨2,⟨[1,4,8,96,128],[1,13,12,224,128,96,5,97,225],false⟩⟩

def basesFiveTwo : List Profile :=
  (search flexible 1 nextFiveTwo.later).flatMap (restore firstFive.later nextFiveTwo)

def completeFiveTwo : Profile → List Profile :=
  restore initial firstFive

private theorem completeFiveTwo_0 :
    ((basesFiveTwo.drop 0).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_1 :
    ((basesFiveTwo.drop 1).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_2 :
    ((basesFiveTwo.drop 2).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_3 :
    ((basesFiveTwo.drop 3).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_4 :
    ((basesFiveTwo.drop 4).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_5 :
    ((basesFiveTwo.drop 5).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_6 :
    ((basesFiveTwo.drop 6).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_7 :
    ((basesFiveTwo.drop 7).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_8 :
    ((basesFiveTwo.drop 8).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_9 :
    ((basesFiveTwo.drop 9).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_10 :
    ((basesFiveTwo.drop 10).take 1).flatMap completeFiveTwo = [] := by
  decide +kernel

private theorem completeFiveTwo_11 :
    (basesFiveTwo.drop 11).flatMap completeFiveTwo = [] := by
  decide +kernel

theorem nextFiveTwo_fails :
    afterSecond firstFive nextFiveTwo = [] := by
  change basesFiveTwo.flatMap completeFiveTwo = []
  rw [← List.drop_zero (l := basesFiveTwo)]
  exact discard completeFiveTwo_0 (
    discard completeFiveTwo_1 (
    discard completeFiveTwo_2 (
    discard completeFiveTwo_3 (
    discard completeFiveTwo_4 (
    discard completeFiveTwo_5 (
    discard completeFiveTwo_6 (
    discard completeFiveTwo_7 (
    discard completeFiveTwo_8 (
    discard completeFiveTwo_9 (
    discard completeFiveTwo_10 (
    completeFiveTwo_11)))))))))))

def nextFiveProper : Deletion := ⟨1,⟨[14,224],[14,224],false⟩⟩

theorem nextFiveProper_fails :
    afterSecond firstFive nextFiveProper = [] := by
  decide +kernel

def nextFiveDummy : Deletion := ⟨1,⟨[128,96,8,4,2],[2,14,12,224,128,96,4],true⟩⟩

def basesFiveDummy : List Profile :=
  search flexible 1 nextFiveDummy.later

def completeFiveDummy : Profile → List Profile :=
  fun p => (restore firstFive.later nextFiveDummy p).flatMap (restore initial firstFive)

private theorem completeFiveDummy_0 :
    ((basesFiveDummy.drop 0).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_4 :
    ((basesFiveDummy.drop 4).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_8 :
    ((basesFiveDummy.drop 8).take 3).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_11 :
    ((basesFiveDummy.drop 11).take 1).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_12 :
    ((basesFiveDummy.drop 12).take 1).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_13 :
    ((basesFiveDummy.drop 13).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_17 :
    ((basesFiveDummy.drop 17).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_21 :
    ((basesFiveDummy.drop 21).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_25 :
    ((basesFiveDummy.drop 25).take 1).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_26 :
    ((basesFiveDummy.drop 26).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_30 :
    ((basesFiveDummy.drop 30).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_34 :
    ((basesFiveDummy.drop 34).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_38 :
    ((basesFiveDummy.drop 38).take 4).flatMap completeFiveDummy = [] := by
  decide +kernel

private theorem completeFiveDummy_42 :
    (basesFiveDummy.drop 42).flatMap completeFiveDummy = [] := by
  decide +kernel

theorem nextFiveDummy_fails :
    afterSecond firstFive nextFiveDummy = [] := by
  rw [afterSecond, List.flatMap_assoc]
  change basesFiveDummy.flatMap completeFiveDummy = []
  rw [← List.drop_zero (l := basesFiveDummy)]
  exact discard completeFiveDummy_0 (
    discard completeFiveDummy_4 (
    discard completeFiveDummy_8 (
    discard completeFiveDummy_11 (
    discard completeFiveDummy_12 (
    discard completeFiveDummy_13 (
    discard completeFiveDummy_17 (
    discard completeFiveDummy_21 (
    discard completeFiveDummy_25 (
    discard completeFiveDummy_26 (
    discard completeFiveDummy_30 (
    discard completeFiveDummy_34 (
    discard completeFiveDummy_38 (
    completeFiveDummy_42)))))))))))))

def nextFiveFull : Deletion := ⟨1,⟨[238],[],false⟩⟩

theorem nextFiveFull_fails :
    afterSecond firstFive nextFiveFull = [] := by
  decide +kernel

theorem firstFive_branches :
    flexible 1 firstFive.later =
      [nextFiveZero, nextFiveEight, nextFiveGroup, nextFiveFour, nextFiveThree, nextFiveTwo, nextFiveProper, nextFiveDummy, nextFiveFull] := by
  decide +kernel

theorem firstFive_fails :
    afterFirst firstFive = [] := by
  rw [first_unfold, firstFive_branches]
  exact cons_nil nextFiveZero_fails (
      cons_nil nextFiveEight_fails (
      cons_nil nextFiveGroup_fails (
      cons_nil nextFiveFour_fails (
      cons_nil nextFiveThree_fails (
      cons_nil nextFiveTwo_fails (
      cons_nil nextFiveProper_fails (
      cons_nil nextFiveDummy_fails (
      cons_nil nextFiveFull_fails (
      List.flatMap_nil)))))))))

end

end CassThreeTrees
