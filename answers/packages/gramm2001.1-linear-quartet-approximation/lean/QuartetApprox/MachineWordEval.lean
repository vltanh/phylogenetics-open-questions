module
public import QuartetApprox.MachineCompilerPolynomial
@[expose] public section
namespace QuartetApprox

namespace WordConfig

def mapState {K : Nat} {Q R : Type} (f : Q → R) (c : WordConfig K Q) : WordConfig K R :=
  ⟨f c.state,c.registers⟩

end WordConfig

namespace WordInstruction

def mapState {K : Nat} {Q R : Type} (f : Q → R) : WordInstruction K Q → WordInstruction K R
  | .halt => .halt
  | .push i b next => .push i b (f next)
  | .pop i empty zero one => .pop i (f empty) (f zero) (f one)

end WordInstruction

namespace WordProgram
variable {K : Nat} {Q : Type}

/-- Halt with the complete register file, so subprograms can be composed
without assuming that any private scratch register was preserved. -/
def eval (P : WordProgram K Q) : Nat → WordConfig K Q → Option (WordConfig K Q)
  | 0,_ => none
  | fuel+1,c => match P.step c with
    | none => some c
    | some next => P.eval fuel next

theorem run_eq_eval (P : WordProgram K Q) (fuel : Nat) (c : WordConfig K Q) :
    P.run fuel c=(P.eval fuel c).map (fun c => c.registers 0) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    cases hs : P.step c with
    | none => simp only [run,eval,hs,Option.map_some]
    | some next => simpa only [run,eval,hs] using ih next

theorem eval_add_fuel (P : WordProgram K Q) (fuel extra : Nat) (c out : WordConfig K Q)
    (h : P.eval fuel c=some out) : P.eval (fuel+extra) c=some out := by
  induction fuel generalizing c with
  | zero => simp [eval] at h
  | succ fuel ih =>
    rw [Nat.succ_add]
    cases hs : P.step c with
    | none => simpa only [eval,hs] using h
    | some next =>
      simp only [eval,hs] at h ⊢
      exact ih next h

theorem eval_halts (P : WordProgram K Q) (fuel : Nat) (c out : WordConfig K Q)
    (h : P.eval fuel c=some out) : P.step out=none := by
  induction fuel generalizing c with
  | zero => simp [eval] at h
  | succ fuel ih =>
    cases hs : P.step c with
    | none =>
      simp only [eval,hs,Option.some.injEq] at h
      subst out
      exact hs
    | some next =>
      simp only [eval,hs] at h
      exact ih next h

theorem eval_some_of_run (P : WordProgram K Q) (fuel : Nat) (c : WordConfig K Q) (out : List Bool)
    (h : P.run fuel c=some out) :
    ∃ final : WordConfig K Q,P.eval fuel c=some final ∧ final.registers 0=out := by
  rw [run_eq_eval] at h
  cases he : P.eval fuel c with
  | none => simp only [he,Option.map_none,reduceCtorEq] at h
  | some final => exact ⟨final,rfl,by simpa only [he,Option.map_some,Option.some.injEq] using h⟩

/-- Renaming finite states preserves each actual word-register instruction. -/
theorem step_map_at {R : Type} (P : WordProgram K Q) (D : WordProgram K R) (f : Q → R)
    (c : WordConfig K Q) (hc : D.code (f c.state)=(P.code c.state).mapState f) :
    D.step (c.mapState f)=(P.step c).map (WordConfig.mapState f) := by
  cases hp : P.code c.state with
  | halt => simp only [step,WordConfig.mapState,hc,hp,WordInstruction.mapState,Option.map_none]
  | push i b next =>
      simp only [step,WordConfig.mapState,hc,hp,WordInstruction.mapState,Option.map_some]
  | pop i empty zero one =>
    cases hr : c.registers i with
    | nil => simp only [step,WordConfig.mapState,hc,hp,hr,WordInstruction.mapState,Option.map_some]
    | cons b bs =>
      cases b <;> simp [step,WordConfig.mapState,hc,hp,hr,WordInstruction.mapState]

theorem eval_mapState {R : Type} (P : WordProgram K Q) (D : WordProgram K R) (f : Q → R)
    (hc : ∀ q,D.code (f q)=(P.code q).mapState f) (fuel : Nat) (c : WordConfig K Q) :
    D.eval fuel (c.mapState f)=(P.eval fuel c).map (WordConfig.mapState f) := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    rw [eval,step_map_at P D f c (hc c.state)]
    cases hs : P.step c with
    | none => simp only [eval,hs,Option.map_none,Option.map_some]
    | some next => simpa only [eval,hs,Option.map_some] using ih next

end WordProgram
end QuartetApprox
