module
public import QuartetApprox.TreeWordQuery
@[expose] public section
namespace QuartetApprox
inductive TreeWordPresenceState where | test | clear | yes | no
  deriving DecidableEq
instance : Fintype TreeWordPresenceState where
  elems := {.test,.clear,.yes,.no}
  complete q := by cases q <;> simp
namespace TreeWordPresence
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ)
variable {K : Nat}

def program (register : Fin (K+1)) : WordProgram K TreeWordPresenceState where
  start := .test
  code q := match q with
    | .test => .pop register .no .clear .clear
    | .clear => .pop register .yes .clear .clear
    | .yes | .no => .halt

def resultState (k : Nat) : TreeWordPresenceState := if k=0 then .no else .yes

theorem clear_eval (register : Fin (K+1)) (k : Nat) (r : RegisterFile K)
    (hk : r register=unary k) (future : Nat) :
    (program register).eval (k+1+future) ⟨.clear,r⟩=
      (program register).eval future ⟨.yes,Function.update r register []⟩ := by
  induction k generalizing r with
  | zero =>
    have hr : Function.update r register []=r := by rw [← unary_zero,← hk,Function.update_eq_self]
    rw [show 0+1+future=future+1 by omega]
    simp [eval,step,program,hk,unary_zero,hr]
  | succ k ih =>
    rw [show (k+1)+1+future=(k+1+future)+1 by omega]
    have hstep : (program register).eval ((k+1+future)+1) ⟨.clear,r⟩=
        (program register).eval (k+1+future) ⟨.clear,Function.update r register (unary k)⟩ := by
      simp [eval,step,program,hk,unary_succ]
    rw [hstep,ih _ (by simp),Function.update_idem]

/-- Test and clear a concrete unary counter. A finite terminal control state
+records whether it was positive, with exact linear word clock. -/
theorem eval_presence (register : Fin (K+1)) (k : Nat) (r : RegisterFile K)
    (hk : r register=unary k) :
    (program register).eval (k+2) ⟨.test,r⟩=
      some ⟨resultState k,Function.update r register []⟩ := by
  cases k with
  | zero =>
    have hr : Function.update r register []=r := by rw [← unary_zero,← hk,Function.update_eq_self]
    simp [eval,step,program,hk,unary_zero,resultState,hr]
  | succ k =>
    rw [show (k+1)+2=(k+1+1)+1 by omega]
    have hstep : (program register).eval ((k+1+1)+1) ⟨.test,r⟩=
        (program register).eval (k+1+1) ⟨.clear,Function.update r register (unary k)⟩ := by
      simp [eval,step,program,hk,unary_succ]
    rw [hstep,clear_eval register k _ (by simp) 1,Function.update_idem]
    simp [eval,step,program,resultState]

end TreeWordPresence
end QuartetApprox
