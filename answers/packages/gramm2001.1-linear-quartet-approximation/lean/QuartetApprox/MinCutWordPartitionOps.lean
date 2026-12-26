module
public import QuartetApprox.MinCutWordPartitionEmit
public import QuartetApprox.MinCutWordInitializeRepeatRun
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionOps
open WordProgram
variable {K : Nat}

theorem copy_runs (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot) (S : Nat)
    (r : RegisterFile K) (small : WordBound S r) :
    (copyProgram slot).Runs (10*(S+1)) r (fun final => final=copyRegisters slot r ∧ WordBound S final) := by
  have h := copyProgram_eval slot hi r
  have hr : (copyProgram slot).Runs ((r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10) r
      (fun final => final=copyRegisters slot r ∧ WordBound S final) :=
    ⟨_,h,rfl,AugmentMatrix.copy_bound slot r S small⟩
  exact hr.mono (by have a := small (slot 0); have b := small (slot 1); have c := small (slot 2); omega)

theorem clear_runs (i : Fin (K+1)) (S : Nat) (r : RegisterFile K) (small : WordBound S r) :
    (clearProgram i).Runs (2*(S+1)) r (fun final => final=Function.update r i [] ∧ WordBound S final) := by
  have hr : (clearProgram i).Runs ((r i).length+2) r (fun final => final=Function.update r i [] ∧ WordBound S final) :=
    ⟨_,eval_clearProgram i r,rfl,small.update _ _ _ [] (by simp)⟩
  exact hr.mono (by have a := small i; omega)

theorem move_runs (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot) (S : Nat)
    (word tail : List Bool) (r : RegisterFile K) (small : WordBound S r)
    (source : r (slot 0)=word) (dest : r (slot 1)=tail) (room : word.length+tail.length≤S) :
    (addProgram slot).Runs (2*(S+1)) r (fun final => final=moveRegisters slot word tail r ∧ WordBound S final) := by
  have hr : (addProgram slot).Runs (2*word.length+2) r
      (fun final => final=moveRegisters slot word tail r ∧ WordBound S final) :=
    ⟨_,eval_move slot hi word tail r source dest,rfl,
      (small.update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using room)⟩
  exact hr.mono (by omega)

end QuartetApprox.MinCut.Word.PartitionOps
