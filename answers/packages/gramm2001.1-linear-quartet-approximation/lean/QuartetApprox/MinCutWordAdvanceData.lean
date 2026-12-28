module
public import QuartetApprox.MinCutWordReadAt
@[expose] public section
namespace QuartetApprox.MinCut.Word

theorem stateWord_advance_self {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n) :
    stateWord (Flow.advance state x y) y=encodeWord (nodeWord y)++stateWord state x := by
  cases hx : state x <;> simp [stateWord,Flow.advance,Function.update_self,hx,pathWord]

theorem stateWord_advance_ne {n : Nat} (state : Flow.SearchState (Fin n)) (x y z : Fin n)
    (hzy : z≠y) : stateWord (Flow.advance state x y) z=stateWord state z := by
  simp only [stateWord,Flow.advance,Function.update_of_ne hzy]

theorem finRange_map_update {n : Nat} {α : Type} (entry : Fin n → α) (y : Fin n) (new : α) :
    (List.finRange n).map (Function.update entry y new)=
      (((List.finRange n).map entry).take y.val)++new::(((List.finRange n).map entry).drop (y.val+1)) := by
  rw [List.Nodup.map_update (List.nodup_finRange n)]
  simp only [List.mem_finRange,List.idxOf_finRange,ite_true]
  rw [List.set_eq_take_append_cons_drop,if_pos (by simpa using y.isLt)]

theorem stateArray_advance {n : Nat} (state : Flow.SearchState (Fin n)) (x y : Fin n) :
    stateArray (Flow.advance state x y)=
      encodeWords ((stateReadAt state y).before++
        (encodeWord (nodeWord y)++stateWord state x)::(stateReadAt state y).after) := by
  have values : stateWord (Flow.advance state x y)=
      Function.update (stateWord state) y (encodeWord (nodeWord y)++stateWord state x) := by
    funext z
    by_cases hzy : z=y
    · subst z
      simp only [Function.update_self,stateWord_advance_self]
    · simp only [Function.update_of_ne hzy,stateWord_advance_ne state x y z hzy]
  unfold stateArray
  rw [values,finRange_map_update]
  rfl

end QuartetApprox.MinCut.Word
