module

public import CassThreeTrees.SearchFacts

@[expose] public section
namespace CassThreeTrees

section

open Finset

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def firstOne : Deletion := ⟨1,⟨[128,64,32,16,12,2],[2,14,12,240,144,96,30,28,224,112,48],false⟩⟩

def nextOneZero : Deletion := ⟨0,⟨[128,64,32,16,12,2],[2,14,12,240,144,96,30,28,224,112,48],false⟩⟩

theorem nextOneZero_fails :
    afterSecond firstOne nextOneZero = [] := by
  decide +kernel

def nextOneEight : Deletion := ⟨128,⟨[2,12,16,32,64],[2,14,12,112,16,96,30,28,48],false⟩⟩

def basesOneEight : List Profile :=
  (search flexible 1 nextOneEight.later).flatMap (restore firstOne.later nextOneEight)

def completeOneEight : Profile → List Profile :=
  restore initial firstOne

private theorem completeOneEight_0 :
    ((basesOneEight.drop 0).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_1 :
    ((basesOneEight.drop 1).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_2 :
    ((basesOneEight.drop 2).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_3 :
    ((basesOneEight.drop 3).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_4 :
    ((basesOneEight.drop 4).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_5 :
    ((basesOneEight.drop 5).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_6 :
    ((basesOneEight.drop 6).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_7 :
    ((basesOneEight.drop 7).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_8 :
    ((basesOneEight.drop 8).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_9 :
    ((basesOneEight.drop 9).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_10 :
    ((basesOneEight.drop 10).take 1).flatMap completeOneEight = [] := by
  decide +kernel

private theorem completeOneEight_11 :
    (basesOneEight.drop 11).flatMap completeOneEight = [] := by
  decide +kernel

theorem nextOneEight_fails :
    afterSecond firstOne nextOneEight = [] := by
  change basesOneEight.flatMap completeOneEight = []
  rw [← List.drop_zero (l := basesOneEight)]
  exact discard completeOneEight_0 (
    discard completeOneEight_1 (
    discard completeOneEight_2 (
    discard completeOneEight_3 (
    discard completeOneEight_4 (
    discard completeOneEight_5 (
    discard completeOneEight_6 (
    discard completeOneEight_7 (
    discard completeOneEight_8 (
    discard completeOneEight_9 (
    discard completeOneEight_10 (
    completeOneEight_11)))))))))))

def nextOneSeven : Deletion := ⟨64,⟨[2,12,16,32,128],[2,14,12,176,144,32,30,28,160,48],false⟩⟩

theorem nextOneSeven_fails :
    afterSecond firstOne nextOneSeven = [] := by
  decide +kernel

def nextOneSix : Deletion := ⟨32,⟨[2,12,16,64,128],[2,14,12,208,144,64,30,28,192,80,16],false⟩⟩

theorem nextOneSix_fails :
    afterSecond firstOne nextOneSix = [] := by
  decide +kernel

def nextOneProper : Deletion := ⟨16,⟨[14,224],[14,224],false⟩⟩

theorem nextOneProper_fails :
    afterSecond firstOne nextOneProper = [] := by
  decide +kernel

def nextOneDummy : Deletion := ⟨16,⟨[128,64,32,12,2],[2,14,12,224,128,96,32],true⟩⟩

def basesOneDummy : List Profile :=
  search flexible 1 nextOneDummy.later

def completeOneDummy : Profile → List Profile :=
  fun p => (restore firstOne.later nextOneDummy p).flatMap (restore initial firstOne)

private theorem completeOneDummy_0 :
    ((basesOneDummy.drop 0).take 2).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_2 :
    ((basesOneDummy.drop 2).take 1).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_3 :
    ((basesOneDummy.drop 3).take 1).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_4 :
    ((basesOneDummy.drop 4).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_8 :
    ((basesOneDummy.drop 8).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_12 :
    ((basesOneDummy.drop 12).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_16 :
    ((basesOneDummy.drop 16).take 2).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_18 :
    ((basesOneDummy.drop 18).take 1).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_19 :
    ((basesOneDummy.drop 19).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_23 :
    ((basesOneDummy.drop 23).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_27 :
    ((basesOneDummy.drop 27).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_31 :
    ((basesOneDummy.drop 31).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_35 :
    ((basesOneDummy.drop 35).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_39 :
    ((basesOneDummy.drop 39).take 4).flatMap completeOneDummy = [] := by
  decide +kernel

private theorem completeOneDummy_43 :
    (basesOneDummy.drop 43).flatMap completeOneDummy = [] := by
  decide +kernel

theorem nextOneDummy_fails :
    afterSecond firstOne nextOneDummy = [] := by
  rw [afterSecond, List.flatMap_assoc]
  change basesOneDummy.flatMap completeOneDummy = []
  rw [← List.drop_zero (l := basesOneDummy)]
  exact discard completeOneDummy_0 (
    discard completeOneDummy_2 (
    discard completeOneDummy_3 (
    discard completeOneDummy_4 (
    discard completeOneDummy_8 (
    discard completeOneDummy_12 (
    discard completeOneDummy_16 (
    discard completeOneDummy_18 (
    discard completeOneDummy_19 (
    discard completeOneDummy_23 (
    discard completeOneDummy_27 (
    discard completeOneDummy_31 (
    discard completeOneDummy_35 (
    discard completeOneDummy_39 (
    completeOneDummy_43))))))))))))))

def nextOneGroup : Deletion := ⟨12,⟨[2,16,32,64,128],[2,240,144,96,18,16,224,112,48],false⟩⟩

theorem nextOneGroup_fails :
    afterSecond firstOne nextOneGroup = [] := by
  decide +kernel

def nextOneTwo : Deletion := ⟨2,⟨[12,16,32,64,128],[12,240,144,96,28,224,112,48],false⟩⟩

theorem nextOneTwo_fails :
    afterSecond firstOne nextOneTwo = [] := by
  decide +kernel

def nextOneFull : Deletion := ⟨16,⟨[238],[],false⟩⟩

theorem nextOneFull_fails :
    afterSecond firstOne nextOneFull = [] := by
  decide +kernel

theorem firstOne_branches :
    flexible 1 firstOne.later =
      [nextOneZero, nextOneEight, nextOneSeven, nextOneSix, nextOneProper, nextOneDummy, nextOneGroup, nextOneTwo, nextOneFull] := by
  decide +kernel

theorem firstOne_fails :
    afterFirst firstOne = [] := by
  rw [first_unfold, firstOne_branches]
  exact cons_nil nextOneZero_fails (
      cons_nil nextOneEight_fails (
      cons_nil nextOneSeven_fails (
      cons_nil nextOneSix_fails (
      cons_nil nextOneProper_fails (
      cons_nil nextOneDummy_fails (
      cons_nil nextOneGroup_fails (
      cons_nil nextOneTwo_fails (
      cons_nil nextOneFull_fails (
      List.flatMap_nil)))))))))

end

end CassThreeTrees
