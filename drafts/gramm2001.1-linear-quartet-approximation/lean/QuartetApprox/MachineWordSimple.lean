module
public import QuartetApprox.MachineWordArrayWrite
@[expose] public section
namespace QuartetApprox

inductive WordMoveState where
  | read
  | emit (b : Bool)
  | halt
  deriving DecidableEq,Fintype

namespace WordMove
open WordProgram

def program : WordProgram 1 WordMoveState where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt (.emit false) (.emit true)
    | .emit b => .push 1 b .read
    | .halt => .halt

theorem eval_move (word tail : List Bool) :
    program.eval (2*word.length+2) ⟨.read,![word,tail]⟩=
      some ⟨.halt,![[],word.reverse++tail]⟩ := by
  have h := WordProgram.reverse_eval program .read .halt (.emit false) (.emit true)
    0 1 (by decide) rfl rfl rfl word ![word,tail] rfl 1
  simpa [eval,step,program,Function.update,Nat.add_assoc] using h

/-- Unary addition is an actual word transfer. The source is consumed,
and the existing target supplies the second summand. -/
theorem eval_add (a b : Nat) :
    program.eval (2*a+2) ⟨.read,![List.replicate a true,List.replicate b true]⟩=
      some ⟨.halt,![[],List.replicate (a+b) true]⟩ := by
  simpa only [List.length_replicate,List.reverse_replicate,← List.replicate_add] using
    eval_move (List.replicate a true) (List.replicate b true)

end WordMove

inductive WordTestState where
  | read
  | restore (b : Bool)
  | empty
  | nonempty
  deriving DecidableEq,Fintype

namespace WordTest
open WordProgram
variable {K : Nat}

/-- Inspect one word without changing it. The finite terminal state is
available to the checked branch compiler. -/
def program (i : Fin (K+1)) : WordProgram K WordTestState where
  start := .read
  code q := match q with
    | .read => .pop i .empty (.restore false) (.restore true)
    | .restore b => .push i b .nonempty
    | .empty | .nonempty => .halt

theorem eval_empty (i : Fin (K+1)) (r : RegisterFile K) (hr : r i=[]) :
    (program i).eval 2 ⟨.read,r⟩=some ⟨.empty,r⟩ := by
  simp [eval,step,program,hr]

theorem eval_nonempty (i : Fin (K+1)) (r : RegisterFile K) (b : Bool) (bs : List Bool)
    (hr : r i=b::bs) : (program i).eval 3 ⟨.read,r⟩=some ⟨.nonempty,r⟩ := by
  have hu : Function.update r i (b::bs)=r := by
    rw [← hr]
    exact Function.update_eq_self i r
  cases b <;> simp [eval,step,program,hr,Function.update_idem,hu]

end WordTest
end QuartetApprox
