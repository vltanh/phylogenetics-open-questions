module
public import QuartetApprox.TreeWordCorrectionData
public import QuartetApprox.Corrections
@[expose] public section
namespace QuartetApprox.TreeWordCorrection

/-- The numeric controller obeys the original clade-placement correction
model for every edge-ID decoder; head priority is exactly preserved. -/
theorem patchPlacement_result (edge : Nat → Finset Nat) (base : Nat → Nat)
    (edits : List (Nat×Nat)) (x : Nat) :
    patchPlacement (fun y => edge (base y)) (edits.map (fun e => (e.1,edge e.2))) x=
      edge (result x (base x) edits) := by
  induction edits with
  | nil => rfl
  | cons edit edits ih =>
    by_cases h : x=edit.1 <;> simp [patchPlacement,result_cons,h,ih,Function.update]

theorem result_lt (x old E : Nat) (edits : List (Nat×Nat)) (initial : old<E)
    (bounded : ∀ edit∈edits,edit.2<E) : result x old edits<E := by
  induction edits with
  | nil => exact initial
  | cons e es ih =>
    have head := bounded e (by simp)
    have tail := ih (fun edit h => bounded edit (List.mem_cons_of_mem e h))
    by_cases same : x=e.1
    · simpa only [result_cons,same,ite_true] using head
    · simpa only [result_cons,same,ite_false] using tail

end QuartetApprox.TreeWordCorrection
