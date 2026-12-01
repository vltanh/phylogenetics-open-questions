module
public import QuartetApprox.MachineWordEval
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q R : Type}

inductive SequenceState (Q R : Type) where
  | first (q : Q)
  | second (r : R)
  | restore
  deriving DecidableEq,Fintype

/-- A real two-instruction return preserves every register: a temporary
leading bit is pushed at register0 and immediately popped again. -/
def sequence (A : WordProgram K Q) (B : WordProgram K R) : WordProgram K (SequenceState Q R) where
  start := .first A.start
  code q := match q with
    | .first q => match A.code q with
      | .halt => .push 0 false .restore
      | cmd => cmd.mapState .first
    | .second r => (B.code r).mapState .second
    | .restore => .pop 0 (.second B.start) (.second B.start) (.second B.start)

theorem sequence_return (A : WordProgram K Q) (B : WordProgram K R) (q : Q)
    (r : RegisterFile K) (hq : A.code q=.halt) (fuel : Nat) :
    (sequence A B).eval (fuel+2) ⟨.first q,r⟩=
      (sequence A B).eval fuel ⟨.second B.start,r⟩ := by
  simp only [eval,step,sequence,hq,Function.update_self,Function.update_idem,
    Function.update_eq_self,ite_self]

theorem sequence_step_first (A : WordProgram K Q) (B : WordProgram K R) (c : WordConfig K Q)
    (hc : A.code c.state≠.halt) :
    (sequence A B).step (c.mapState .first)=(A.step c).map (WordConfig.mapState .first) := by
  apply step_map_at
  cases h : A.code c.state with
  | halt => exact False.elim (hc h)
  | push i b q => simp only [sequence,h]
  | pop i empty zero one => simp only [sequence,h]

theorem sequence_eval_second (A : WordProgram K Q) (B : WordProgram K R)
    (fuel : Nat) (c : WordConfig K R) :
    (sequence A B).eval fuel (c.mapState .second)=
      (B.eval fuel c).map (WordConfig.mapState .second) :=
  eval_mapState B (sequence A B) SequenceState.second (by intro r; rfl) fuel c

/-- Sequential composition preserves the complete register file and adds one
to the sum of the two supplied halting clocks. -/
theorem sequence_eval (A : WordProgram K Q) (B : WordProgram K R)
    (fuelA : Nat) (c a : WordConfig K Q) (fuelB : Nat) (b : WordConfig K R)
    (hA : A.eval fuelA c=some a) (hB : B.eval fuelB ⟨B.start,a.registers⟩=some b) :
    (sequence A B).eval (fuelA+fuelB+1) (c.mapState .first)=some (b.mapState .second) := by
  induction fuelA generalizing c with
  | zero => simp [eval] at hA
  | succ fuelA ih =>
    cases hs : A.step c with
    | none =>
      have hc := step_none A c hs
      have ha : c=a := by simpa only [eval,hs,Option.some.injEq] using hA
      subst a
      have hb := sequence_eval_second A B fuelB ⟨B.start,c.registers⟩
      rw [hB,Option.map_some] at hb
      have hj := sequence_return A B c.state c.registers hc fuelB
      have hh := hj.trans hb
      have hp := eval_add_fuel (sequence A B) (fuelB+2) fuelA (c.mapState .first) (b.mapState .second) hh
      simpa only [show (fuelA+1)+fuelB+1=(fuelB+2)+fuelA by omega] using hp
    | some next =>
      have ha : A.eval fuelA next=some a := by simpa only [eval,hs] using hA
      have hi := ih next ha
      have hc : A.code c.state≠.halt := by intro h; simp [step,h] at hs
      rw [show (fuelA+1)+fuelB+1=(fuelA+fuelB+1)+1 by omega,
        eval,sequence_step_first A B c hc,hs,Option.map_some]
      exact hi

end QuartetApprox.WordProgram
