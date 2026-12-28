module
public import QuartetApprox.MachineAnchorFourth
@[expose] public section
namespace QuartetApprox.AnchorInputMachine

def groupValues (n : Nat) (groups : Nat → List (Fin 3)) (cursor : Nat) :=
  ((List.range n).drop cursor).flatMap groups

def groupAccum (n : Nat) (emits : Nat → List (Fin 3)) (cursor : Nat) (acc : List Bool) :=
  ((List.range n).take cursor).foldl (fun acc i => (tagStream (emits i)).reverse++acc) acc

@[simp] theorem groupValues_end (n : Nat) (groups : Nat → List (Fin 3)) : groupValues n groups n=[] := by
  have hd := List.drop_length (l := List.range n)
  simp only [List.length_range] at hd
  simp only [groupValues,hd,List.flatMap_nil]

@[simp] theorem groupAccum_zero (n : Nat) (emits : Nat → List (Fin 3)) (acc : List Bool) :
    groupAccum n emits 0 acc=acc := by simp [groupAccum]

theorem groupValues_step (n cursor : Nat) (groups : Nat → List (Fin 3)) (hc : cursor<n) :
    groupValues n groups cursor=groups cursor++groupValues n groups (cursor+1) := by
  have hd := List.drop_eq_getElem_cons (l := List.range n) (i := cursor) (by simpa using hc)
  rw [List.getElem_range (by simpa using hc)] at hd
  unfold groupValues
  rw [hd,List.flatMap_cons]

theorem groupAccum_step (n cursor : Nat) (emits : Nat → List (Fin 3)) (acc : List Bool) (hc : cursor<n) :
    groupAccum n emits (cursor+1) acc=(tagStream (emits cursor)).reverse++groupAccum n emits cursor acc := by
  have ht := List.take_succ_eq_append_getElem (l := List.range n) (i := cursor) (by simpa using hc)
  rw [List.getElem_range (by simpa using hc)] at ht
  unfold groupAccum
  rw [ht]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem foldl_tagGroups {α : Type} (xs : List α) (emits : α → List (Fin 3)) (acc : List Bool) :
    xs.foldl (fun acc i => (tagStream (emits i)).reverse++acc) acc=
      (tagStream (xs.flatMap emits)).reverse++acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons,tagStream_append,List.reverse_append,List.append_assoc]

theorem groupAccum_end (n : Nat) (emits : Nat → List (Fin 3)) (acc : List Bool) :
    groupAccum n emits n acc=(tagStream ((List.range n).flatMap emits)).reverse++acc := by
  unfold groupAccum
  rw [show (List.range n).take n=List.range n by simp]
  exact foldl_tagGroups (List.range n) emits acc

end QuartetApprox.AnchorInputMachine
