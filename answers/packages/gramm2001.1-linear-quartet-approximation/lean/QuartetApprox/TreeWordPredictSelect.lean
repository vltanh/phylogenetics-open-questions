module
public import QuartetApprox.TreeWordPredictPairs
public import QuartetApprox.TreeWordWriteUnary
@[expose] public section
namespace QuartetApprox.TreeWordPredictSelect
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 7000
set_option synthInstance.maxSize 20000

def finish {K : Nat} (bound : Nat) (value : Fin (bound+1)) (flag loc : Fin (K+1))
    (q : WordTestState) :=
  chooseProgram (TreeWordWriteUnary.program bound value loc) (haltProgram K) (q==.nonempty)
def program {K : Nat} (bound : Nat) (value : Fin (bound+1)) (flag loc : Fin (K+1)) :=
  branch (WordTest.program flag) (finish bound value flag loc)

theorem runs_select {K : Nat} (bound : Nat) (value : Fin (bound+1)) (flag loc : Fin (K+1))
    (S : Nat) (hbound : bound ≤ S) (ok : Bool) (r : RegisterFile K)
    (hflag : r flag=TreeWordPredictPairs.flagWord ok) (small : WordBound S r) :
    (program bound value flag loc).Runs (10*(S+1)) r (fun final =>
      final=(if ok then Function.update r loc (unary value.val) else r) ∧ WordBound S final) := by
  cases ok
  · have ht := WordTest.eval_empty flag r (by simpa [TreeWordPredictPairs.flagWord] using hflag)
    have hc := chooseProgram_eval_right (TreeWordWriteUnary.program bound value loc) (haltProgram K)
      false 1 ⟨(),r⟩
    rw [haltProgram_eval,Option.map_some] at hc
    have hf : (finish bound value flag loc .empty).eval 1
        ⟨(finish bound value flag loc .empty).start,r⟩=some ⟨.inr (),r⟩ := by
      simpa only [finish,show (WordTestState.empty==WordTestState.nonempty)=false from rfl,
        chooseProgram,haltProgram,WordConfig.mapState,Bool.false_eq_true,ite_false] using hc
    have hh := branch_eval (WordTest.program flag) (finish bound value flag loc) 2 _
      ⟨.empty,r⟩ 1 ⟨.inr (),r⟩ ht hf
    have hr : (program bound value flag loc).Runs (2+1+1) r
        (fun final => final=r ∧ WordBound S final) := ⟨_,hh,rfl,small⟩
    exact hr.mono (by omega)
  · have ht := WordTest.eval_nonempty flag r true [] (by simpa [TreeWordPredictPairs.flagWord] using hflag)
    have hw := TreeWordWriteUnary.eval_write bound value loc r
    have hc := chooseProgram_eval_left (TreeWordWriteUnary.program bound value loc) (haltProgram K)
      true ((r loc).length+value.val+4) ⟨(TreeWordWriteUnary.program bound value loc).start,r⟩
    rw [hw,Option.map_some] at hc
    have hf : (finish bound value flag loc .nonempty).eval ((r loc).length+value.val+4)
        ⟨(finish bound value flag loc .nonempty).start,r⟩=
        some ⟨.inl (.second 0),Function.update r loc (unary value.val)⟩ := by
      simpa only [finish,beq_self_eq_true,chooseProgram,ite_true,WordConfig.mapState] using hc
    have hh := branch_eval (WordTest.program flag) (finish bound value flag loc) 3 _
      ⟨.nonempty,r⟩ _ ⟨.inl (.second 0),Function.update r loc (unary value.val)⟩ ht hf
    have hr : (program bound value flag loc).Runs (3+((r loc).length+value.val+4)+1) r
        (fun final => final=Function.update r loc (unary value.val) ∧ WordBound S final) := by
      refine ⟨_,hh,rfl,?_⟩
      exact WordBound.update S r small loc (unary value.val) (by
        simp only [unary,List.length_replicate]
        exact (Nat.le_of_lt_succ value.isLt).trans hbound)
    exact hr.mono (by have hs := small loc; have hv := value.isLt; omega)

end QuartetApprox.TreeWordPredictSelect
