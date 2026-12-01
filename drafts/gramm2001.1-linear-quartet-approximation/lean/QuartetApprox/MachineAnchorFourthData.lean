module
public import QuartetApprox.MachineAnchorLoopsDefs
public import QuartetApprox.MachineAnchorDecoder
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

def fourthValues (n x y z : Nat) (data : Profile) (cursor : Nat) : List (Fin 3) :=
  ((List.range n).drop cursor).filterMap
    (fun w => if StrictQuad x y z w then some (data [x,y,z,w]) else none)

def fourthAccum (n a x y z : Nat) (data : Profile) (cursor : Nat) (acc : List Bool) :=
  ((List.range n).take cursor).foldl
    (fun acc w => if StrictQuad x y z w then selectedAcc a x y z w (data [x,y,z,w]) acc else acc) acc

@[simp] theorem fourthValues_end (n x y z : Nat) (data : Profile) : fourthValues n x y z data n=[] := by
  have hd := List.drop_length (l := List.range n)
  simp only [List.length_range] at hd
  simp only [fourthValues,hd,List.filterMap_nil]

@[simp] theorem fourthAccum_zero (n a x y z : Nat) (data : Profile) (acc : List Bool) :
    fourthAccum n a x y z data 0 acc=acc := by simp [fourthAccum]

theorem fourthValues_step (n x y z cursor : Nat) (data : Profile) (hc : cursor<n) :
    fourthValues n x y z data cursor=
      if StrictQuad x y z cursor then data [x,y,z,cursor]::fourthValues n x y z data (cursor+1)
      else fourthValues n x y z data (cursor+1) := by
  have hd : (List.range n).drop cursor=cursor::(List.range n).drop (cursor+1) := by
    have hd := List.drop_eq_getElem_cons (l := List.range n) (i := cursor) (by simpa using hc)
    rw [List.getElem_range (by simpa using hc)] at hd
    exact hd
  unfold fourthValues
  rw [hd]
  by_cases hq : StrictQuad x y z cursor <;> simp only [List.filterMap_cons,hq,ite_true,ite_false]

theorem fourthAccum_step (n a x y z cursor : Nat) (data : Profile) (acc : List Bool) (hc : cursor<n) :
    fourthAccum n a x y z data (cursor+1) acc=
      if StrictQuad x y z cursor then
        selectedAcc a x y z cursor (data [x,y,z,cursor]) (fourthAccum n a x y z data cursor acc)
      else fourthAccum n a x y z data cursor acc := by
  have ht : (List.range n).take (cursor+1)=(List.range n).take cursor++[cursor] := by
    have ht := List.take_succ_eq_append_getElem (l := List.range n) (i := cursor) (by simpa using hc)
    rw [List.getElem_range (by simpa using hc)] at ht
    exact ht
  unfold fourthAccum
  rw [ht]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem fourth_stream_head (n x y z cursor : Nat) (data : Profile) (suffix : List (Fin 3))
    (hc : cursor<n) (hq : StrictQuad x y z cursor) :
    tagStream (fourthValues n x y z data cursor++suffix)=tagBits (data [x,y,z,cursor])++
      tagStream (fourthValues n x y z data (cursor+1)++suffix) := by
  rw [fourthValues_step n x y z cursor data hc,if_pos hq]
  simp only [List.cons_append,tagStream_cons]

theorem fourth_stream_next (n x y z cursor : Nat) (data : Profile) (suffix : List (Fin 3))
    (hc : cursor<n) :
    (if StrictQuad x y z cursor then tagStream (fourthValues n x y z data (cursor+1)++suffix)
      else tagStream (fourthValues n x y z data cursor++suffix))=
      tagStream (fourthValues n x y z data (cursor+1)++suffix) := by
  by_cases hq : StrictQuad x y z cursor
  · simp only [hq,ite_true]
  · rw [if_neg hq,fourthValues_step n x y z cursor data hc,if_neg hq]

def selectedFourthValues (a x y z : Nat) (data : Profile) (ws : List Nat) : List (Fin 3) :=
  ws.filterMap (fun w => if StrictQuad x y z w ∧ a∈[x,y,z,w]
    then some (decodeAnchor [x,y,z,w] a (data [x,y,z,w])) else none)

@[simp] theorem selectedFourthValues_nil (a x y z : Nat) (data : Profile) :
    selectedFourthValues a x y z data []=[] := rfl

theorem selectedFourthValues_cons (a x y z w : Nat) (data : Profile) (ws : List Nat) :
    selectedFourthValues a x y z data (w::ws)=
      if StrictQuad x y z w ∧ a∈[x,y,z,w] then
        decodeAnchor [x,y,z,w] a (data [x,y,z,w])::selectedFourthValues a x y z data ws
      else selectedFourthValues a x y z data ws := by
  unfold selectedFourthValues
  by_cases h : StrictQuad x y z w ∧ a∈[x,y,z,w] <;> simp only [List.filterMap_cons,h,and_self,true_and,ite_true,ite_false]

theorem foldl_selectedAcc (a x y z : Nat) (data : Profile) (ws : List Nat) (acc : List Bool) :
    ws.foldl (fun acc w => if StrictQuad x y z w then selectedAcc a x y z w (data [x,y,z,w]) acc else acc) acc=
      (tagStream (selectedFourthValues a x y z data ws)).reverse++acc := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons,ih,selectedFourthValues_cons]
    by_cases hq : StrictQuad x y z w
    · have hd := selectedAcc_decode a x y z w (strictQuad_nodup x y z w hq) (data [x,y,z,w]) acc
      by_cases ha : a∈[x,y,z,w] <;>
        simp [hq,ha,hd,tagStream_cons,List.reverse_append,List.append_assoc]
    · simp [hq]

theorem fourthAccum_end (n a x y z : Nat) (data : Profile) (acc : List Bool) :
    fourthAccum n a x y z data n acc=
      (tagStream (selectedFourthValues a x y z data (List.range n))).reverse++acc := by
  unfold fourthAccum
  rw [show (List.range n).take n=List.range n by simp]
  exact foldl_selectedAcc a x y z data (List.range n) acc

end QuartetApprox.AnchorInputMachine
