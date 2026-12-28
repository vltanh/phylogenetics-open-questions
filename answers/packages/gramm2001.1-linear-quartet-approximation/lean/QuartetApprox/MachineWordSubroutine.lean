module
public import QuartetApprox.MachineWordEval
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

/-- Replace a subprogram's halt by a two-instruction return which preserves
the complete register file. Every instruction remains a literal push/pop. -/
theorem subroutine_eval (P : WordProgram K Q) (D : WordProgram K R) (f : Q → R)
    (ret exit : R) (scratch : Fin (K+1))
    (hc : ∀ q,D.code (f q)=match P.code q with
      | .halt => .push scratch false ret
      | instruction => instruction.mapState f)
    (hret : D.code ret=.pop scratch exit exit exit)
    (fuel : Nat) (c final : WordConfig K Q) (he : P.eval fuel c=some final) :
    ∃ cost : Nat,cost ≤ fuel+1 ∧ ∀ future,
      D.eval (cost+future) (c.mapState f)=D.eval future ⟨exit,final.registers⟩ := by
  induction fuel generalizing c with
  | zero => simp only [eval,reduceCtorEq] at he
  | succ fuel ih =>
    cases hcode : P.code c.state with
    | halt =>
      simp only [eval,step,hcode,Option.some.injEq] at he
      subst final
      refine ⟨2,by omega,?_⟩
      intro future
      rw [Nat.add_comm 2 future]
      simp only [eval,step,WordConfig.mapState,hc,hcode,hret,
        Function.update_self,Bool.false_eq_true,ite_false,Function.update_idem,Function.update_eq_self]
    | push i b next =>
      simp only [eval,step,hcode] at he
      obtain ⟨cost,hcost,htrace⟩ := ih ⟨next,Function.update c.registers i (b::c.registers i)⟩ he
      refine ⟨cost+1,by omega,?_⟩
      intro future
      rw [show cost+1+future=(cost+future)+1 by omega]
      simpa only [eval,step,WordConfig.mapState,hc,hcode,WordInstruction.mapState] using htrace future
    | pop i empty zero one =>
      cases hr : c.registers i with
      | nil =>
        simp only [eval,step,hcode,hr] at he
        obtain ⟨cost,hcost,htrace⟩ := ih ⟨empty,c.registers⟩ he
        refine ⟨cost+1,by omega,?_⟩
        intro future
        rw [show cost+1+future=(cost+future)+1 by omega]
        simpa only [eval,step,WordConfig.mapState,hc,hcode,hr,WordInstruction.mapState] using htrace future
      | cons b bs =>
        simp only [eval,step,hcode,hr] at he
        obtain ⟨cost,hcost,htrace⟩ := ih ⟨if b then one else zero,Function.update c.registers i bs⟩ he
        refine ⟨cost+1,by omega,?_⟩
        intro future
        rw [show cost+1+future=(cost+future)+1 by omega]
        cases b <;> simpa only [eval,step,WordConfig.mapState,hc,hcode,hr,WordInstruction.mapState,
          Bool.false_eq_true,ite_false,ite_true] using htrace future

end QuartetApprox.WordProgram
