module
public import QuartetApprox.MachineWordSubroutine
@[expose] public section
namespace QuartetApprox

inductive WordRepeatState (Q : Type) where
  | check
  | body (q : Q)
  | restore
  | halt
  deriving DecidableEq,Fintype

namespace WordProgram
variable {K : Nat} {Q : Type}

/-- A unary bounded loop. Its controller contains only the finite body
states; the variable iteration count lives in an ordinary bit register. -/
def boundedLoop (P : WordProgram K Q) (counter : Fin (K+1)) : WordProgram K (WordRepeatState Q) where
  start := .check
  code q := match q with
    | .check => .pop counter .halt (.body P.start) (.body P.start)
    | .body q => match P.code q with
      | .halt => .push counter false .restore
      | instruction => instruction.mapState .body
    | .restore => .pop counter .check .check .check
    | .halt => .halt

theorem repeat_body_eval (P : WordProgram K Q) (counter : Fin (K+1))
    (fuel : Nat) (c final : WordConfig K Q) (he : P.eval fuel c=some final) :
    ∃ cost : Nat,cost ≤ fuel+1 ∧ ∀ future,
      (P.boundedLoop counter).eval (cost+future) (c.mapState WordRepeatState.body)=
        (P.boundedLoop counter).eval future ⟨.check,final.registers⟩ := by
  exact subroutine_eval P (P.boundedLoop counter) WordRepeatState.body .restore .check counter
    (fun _ => rfl) rfl fuel c final he

/-- The actual loop preserves any supplied invariant whose concrete body
program establishes it. The statement exposes the body execution premise;
it is not an assumed loop, an oracle instruction, or an algorithm claim. -/
theorem repeat_eval (P : WordProgram K Q) (counter : Fin (K+1)) (bodyClock : Nat)
    (invariant : Nat → RegisterFile K → Prop)
    (hbody : ∀ n r,invariant (n+1) r → r counter=List.replicate (n+1) true →
      ∃ final : WordConfig K Q,
        P.eval bodyClock ⟨P.start,Function.update r counter (List.replicate n true)⟩=some final ∧
        final.registers counter=List.replicate n true ∧ invariant n final.registers)
    (n : Nat) (r : RegisterFile K) (hinv : invariant n r)
    (hr : r counter=List.replicate n true) :
    ∃ final : RegisterFile K,invariant 0 final ∧ final counter=[] ∧
      (P.boundedLoop counter).eval (n*(bodyClock+2)+2) ⟨.check,r⟩=some ⟨.halt,final⟩ := by
  induction n generalizing r with
  | zero =>
    refine ⟨r,hinv,by simpa only [List.replicate_zero] using hr,?_⟩
    simp only [Nat.zero_mul,Nat.zero_add,eval,step,boundedLoop,hr,List.replicate_zero]
  | succ n ih =>
    obtain ⟨bodyFinal,hbe,hbc,hbi⟩ := hbody n r hinv hr
    obtain ⟨cost,hcost,htrace⟩ := repeat_body_eval P counter bodyClock _ bodyFinal hbe
    obtain ⟨final,hfi,hfc,hfe⟩ := ih bodyFinal.registers hbi hbc
    refine ⟨final,hfi,hfc,?_⟩
    have hstart : ∀ future,(P.boundedLoop counter).eval (1+future) ⟨.check,r⟩=
        (P.boundedLoop counter).eval future
          ⟨.body P.start,Function.update r counter (List.replicate n true)⟩ := by
      intro future
      rw [Nat.add_comm 1 future]
      simp only [eval,step,boundedLoop,hr,List.replicate_succ,ite_true]
    have he : (P.boundedLoop counter).eval (1+cost+(n*(bodyClock+2)+2)) ⟨.check,r⟩=
        some ⟨.halt,final⟩ := by
      rw [show 1+cost+(n*(bodyClock+2)+2)=1+(cost+(n*(bodyClock+2)+2)) by omega,hstart]
      exact (htrace _).trans hfe
    have hb : 1+cost+(n*(bodyClock+2)+2) ≤ (n+1)*(bodyClock+2)+2 := by
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    have hp := (P.boundedLoop counter).eval_add_fuel _
      ((n+1)*(bodyClock+2)+2-(1+cost+(n*(bodyClock+2)+2))) _ _ he
    simpa only [Nat.add_sub_of_le hb] using hp

end WordProgram
end QuartetApprox
