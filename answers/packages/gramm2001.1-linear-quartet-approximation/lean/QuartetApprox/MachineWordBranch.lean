module
public import QuartetApprox.MachineWordSequence
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

inductive BranchState (Q R : Type) where
  | first (q : Q)
  | restore (q : Q)
  | second (branch : Q) (r : R)
  deriving DecidableEq,Fintype

/-- Select a concrete finite continuation using the first subprogram's
terminal control state. The branch set is fixed and finite. -/
def branch (A : WordProgram K Q) (B : Q → WordProgram K R) : WordProgram K (BranchState Q R) where
  start := .first A.start
  code q := match q with
    | .first q => match A.code q with
      | .halt => .push 0 false (.restore q)
      | instruction => instruction.mapState .first
    | .restore q => .pop 0 (.second q (B q).start) (.second q (B q).start) (.second q (B q).start)
    | .second q r => ((B q).code r).mapState (.second q)

theorem branch_return (A : WordProgram K Q) (B : Q → WordProgram K R) (q : Q)
    (r : RegisterFile K) (hq : A.code q=.halt) (fuel : Nat) :
    (branch A B).eval (fuel+2) ⟨.first q,r⟩=
      (branch A B).eval fuel ⟨.second q (B q).start,r⟩ := by
  simp only [eval,step,branch,hq,Function.update_self,Function.update_idem,
    Function.update_eq_self,ite_self]

theorem branch_step_first (A : WordProgram K Q) (B : Q → WordProgram K R) (c : WordConfig K Q)
    (hc : A.code c.state≠.halt) :
    (branch A B).step (c.mapState .first)=(A.step c).map (WordConfig.mapState .first) := by
  apply step_map_at
  cases h : A.code c.state with
  | halt => exact False.elim (hc h)
  | push i b q => simp only [branch,h]
  | pop i empty zero one => simp only [branch,h]

theorem branch_eval_second (A : WordProgram K Q) (B : Q → WordProgram K R) (q : Q)
    (fuel : Nat) (c : WordConfig K R) :
    (branch A B).eval fuel (c.mapState (.second q))=
      ((B q).eval fuel c).map (WordConfig.mapState (.second q)) :=
  eval_mapState (B q) (branch A B) (BranchState.second q) (by intro r; rfl) fuel c

theorem branch_eval (A : WordProgram K Q) (B : Q → WordProgram K R)
    (fuelA : Nat) (c a : WordConfig K Q) (fuelB : Nat) (b : WordConfig K R)
    (hA : A.eval fuelA c=some a)
    (hB : (B a.state).eval fuelB ⟨(B a.state).start,a.registers⟩=some b) :
    (branch A B).eval (fuelA+fuelB+1) (c.mapState .first)=
      some (b.mapState (.second a.state)) := by
  induction fuelA generalizing c with
  | zero => simp [eval] at hA
  | succ fuelA ih =>
    cases hs : A.step c with
    | none =>
      have hc := step_none A c hs
      have ha : c=a := by simpa only [eval,hs,Option.some.injEq] using hA
      subst a
      have hb := branch_eval_second A B c.state fuelB ⟨(B c.state).start,c.registers⟩
      rw [hB,Option.map_some] at hb
      have hh := (branch_return A B c.state c.registers hc fuelB).trans hb
      have hp := eval_add_fuel (branch A B) (fuelB+2) fuelA
        (c.mapState .first) (b.mapState (.second c.state)) hh
      simpa only [show (fuelA+1)+fuelB+1=(fuelB+2)+fuelA by omega] using hp
    | some next =>
      have ha : A.eval fuelA next=some a := by simpa only [eval,hs] using hA
      have hi := ih next ha
      have hc : A.code c.state≠.halt := by intro h; simp [step,h] at hs
      rw [show (fuelA+1)+fuelB+1=(fuelA+fuelB+1)+1 by omega,
        eval,branch_step_first A B c hc,hs,Option.map_some]
      exact hi

end QuartetApprox.WordProgram
