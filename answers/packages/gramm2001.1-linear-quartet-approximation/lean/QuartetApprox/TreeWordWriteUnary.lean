module
public import QuartetApprox.TreeWordConstant
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordWriteUnary
open WordProgram
open TreeWordRelabel (unary)
variable {K : Nat}

/-- A fixed bound supplies finite control; the selected literal value
changes only its initial state, and no data-dependent instruction is added. -/
def pushes (bound : Nat) (value : Fin (bound+1)) (dst : Fin (K+1)) :
    WordProgram K (Fin ((unary bound).length+1)) :=
  {TreeWordConstant.program (unary bound) dst with
    start := ⟨value.val,by simpa only [unary,List.length_replicate] using value.isLt⟩}
def program (bound : Nat) (value : Fin (bound+1)) (dst : Fin (K+1)) :=
  sequence (clearProgram dst) (pushes bound value dst)

theorem eval_write (bound : Nat) (value : Fin (bound+1)) (dst : Fin (K+1)) (r : RegisterFile K) :
    (program bound value dst).eval ((r dst).length+value.val+4)
      ⟨(program bound value dst).start,r⟩=
      some ⟨.second 0,Function.update r dst (unary value.val)⟩ := by
  have hclear := eval_clearProgram dst r
  have hp := TreeWordConstant.eval_prefix (unary bound) dst value.val
    (by simpa only [unary,List.length_replicate] using Nat.le_of_lt_succ value.isLt)
    (Function.update r dst [])
  have hv : (unary bound).take value.val=unary value.val := by
    simp only [unary,List.take_replicate]
    rw [Nat.min_eq_left (Nat.le_of_lt_succ value.isLt)]
  have he : (pushes bound value dst).eval (value.val+1)
      ⟨(pushes bound value dst).start,Function.update r dst []⟩=
      some ⟨0,Function.update r dst (unary value.val)⟩ := by
    rw [show (pushes bound value dst).start=⟨value.val,by simpa only [unary,List.length_replicate] using value.isLt⟩ from rfl]
    have hm := eval_mapState (TreeWordConstant.program (unary bound) dst) (pushes bound value dst)
      id (by
        intro q
        change (TreeWordConstant.program (unary bound) dst).code q=
          ((TreeWordConstant.program (unary bound) dst).code q).mapState id
        cases (TreeWordConstant.program (unary bound) dst).code q <;> rfl)
      (value.val+1) ⟨⟨value.val,by simpa only [unary,List.length_replicate] using value.isLt⟩,
        Function.update r dst []⟩
    rw [hp,Option.map_some] at hm
    simpa only [WordConfig.mapState,id_eq,hv,Function.update_self,
      List.append_nil,Function.update_idem] using hm
  have hh := sequence_eval (clearProgram dst) (pushes bound value dst) _ _ _ _ _ hclear he
  rw [show (program bound value dst).start=.first false from rfl]
  simpa only [show (r dst).length+2+(value.val+1)+1=(r dst).length+value.val+4 by omega,
    program,WordConfig.mapState] using hh

theorem runs_write (bound : Nat) (value : Fin (bound+1)) (dst : Fin (K+1))
    (S : Nat) (hbound : bound ≤ S) (r : RegisterFile K) (small : WordBound S r) :
    (program bound value dst).Runs (10*(S+1)) r (fun final =>
      final=Function.update r dst (unary value.val) ∧ WordBound S final) := by
  have hr : (program bound value dst).Runs ((r dst).length+value.val+4) r (fun final =>
      final=Function.update r dst (unary value.val) ∧ WordBound S final) := by
    refine ⟨_,eval_write bound value dst r,rfl,?_⟩
    exact WordBound.update S r small dst (unary value.val) (by
      simp only [unary,List.length_replicate]
      exact (Nat.le_of_lt_succ value.isLt).trans hbound)
  exact hr.mono (by have hs := small dst; have hv := value.isLt; omega)

end QuartetApprox.TreeWordWriteUnary
