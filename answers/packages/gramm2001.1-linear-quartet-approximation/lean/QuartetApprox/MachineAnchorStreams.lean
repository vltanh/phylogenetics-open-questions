module
public import QuartetApprox.MachineAnchorChooseOrder
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

def gridFilter {α : Type} (n : Nat) (f : List Nat → Option α) : List α :=
  (List.range n).flatMap (fun x => (List.range n).flatMap (fun y =>
    (List.range n).flatMap (fun z => (List.range n).flatMap
      (fun w => if StrictQuad x y z w then (f [x,y,z,w]).toList else []))))

theorem quadQueries_filterMap {α : Type} (n : Nat) (f : List Nat → Option α) :
    (quadQueries n).filterMap f=gridFilter n f := by
  unfold quadQueries gridFilter
  simp only [List.filterMap_flatMap]
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  apply List.flatMap_congr
  intro z hz
  apply List.flatMap_congr
  intro w hw
  by_cases h : StrictQuad x y z w
  · cases hf : f [x,y,z,w] <;> simp [h,List.filterMap_cons,hf,Option.toList]
  · simp [h]

theorem allGroups_order (n : Nat) (data : Profile) :
    groupValues n (allGroups n data) 0=(choose 4 (List.range n)).map data := by
  rw [choose_range_quad,← List.filterMap_eq_map' (f := data),quadQueries_filterMap]
  simp only [groupValues,allGroups,secondGroups,thirdGroups,fourthValues,gridFilter,List.drop_zero,
    List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  apply List.flatMap_congr
  intro z hz
  simp only [thirdGroups,fourthValues,List.drop_zero,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro w hw
  by_cases h : StrictQuad x y z w <;> simp [h]

theorem allEmits_order (n a : Nat) (data : Profile) :
    (List.range n).flatMap (allEmits n a data)=selectedAnchorValues n a data := by
  rw [selectedAnchorValues,choose_range_quad,quadQueries_filterMap]
  simp only [allEmits,secondEmits,thirdEmits,selectedFourthValues,gridFilter,
    List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro x hx
  apply List.flatMap_congr
  intro y hy
  apply List.flatMap_congr
  intro z hz
  simp only [thirdEmits,selectedFourthValues,List.filterMap_eq_flatMap_toList]
  apply List.flatMap_congr
  intro w hw
  by_cases hq : StrictQuad x y z w <;> by_cases ha : a∈[x,y,z,w] <;> simp [hq,ha]

theorem allEmits_normalized (n a : Nat) (data : Profile) (ha : a<n) :
    (List.range n).flatMap (allEmits n a data)=
      (choose 3 (List.range (n-1))).map (normalizedAnchorData a data) :=
  (allEmits_order n a data).trans (selectedAnchorValues_order n a ha data)

end QuartetApprox.AnchorInputMachine
