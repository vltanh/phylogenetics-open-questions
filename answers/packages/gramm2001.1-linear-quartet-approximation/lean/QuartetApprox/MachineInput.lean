module
public import QuartetApprox.MachineAnchorLookup
@[expose] public section
namespace QuartetApprox

theorem inputCode_tagStream (arity n : Nat) (data : Profile) :
    inputCode arity n data=List.replicate n true++false::
      tagStream ((choose arity (List.range n)).map data) := by
  simp [inputCode,tagStream,tagBits,List.flatMap_map,List.append_assoc]

theorem inputCode_length_tagStream (arity n : Nat) (data : Profile) :
    (inputCode arity n data).length=n+1+2*(choose arity (List.range n)).length := by
  rw [inputCode_tagStream]
  simp only [List.length_append,List.length_replicate,List.length_cons,tagStream_length,List.length_map]
  omega

inductive UnaryHeadState where
  | read
  | emit
  | halt
  deriving DecidableEq

instance : Fintype UnaryHeadState := ⟨{.read,.emit,.halt},by intro q; cases q <;> simp⟩

namespace UnaryHead
open WordProgram

/-- Read the literal unary leaf-count prefix and its false terminator.
The original profile tag stream is preserved, bit for bit. -/
def program : WordProgram 1 UnaryHeadState where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt .halt .emit
    | .emit => .push 1 true .read
    | .halt => .halt

theorem read_eval (n : Nat) (rest : List Bool) (count : Nat) (fuel : Nat) :
    program.eval (2*n+1+fuel)
        ⟨.read,![List.replicate n true++false::rest,List.replicate count true]⟩=
      program.eval fuel ⟨.halt,![rest,List.replicate (n+count) true]⟩ := by
  induction n generalizing count with
  | zero =>
    rw [show 2*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | succ n ih =>
    rw [show 2*(n+1)+1+fuel=(2*n+1+fuel)+2 by omega]
    have hs : program.eval ((2*n+1+fuel)+2)
          ⟨.read,![List.replicate (n+1) true++false::rest,List.replicate count true]⟩=
        program.eval (2*n+1+fuel)
          ⟨.read,![List.replicate n true++false::rest,List.replicate (count+1) true]⟩ := by
      simp [eval,step,program,List.replicate_succ]
    rw [hs,ih]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem eval_inputCode (arity n : Nat) (data : Profile) :
    program.eval (2*n+2) ⟨.read,![inputCode arity n data,[]]⟩=
      some ⟨.halt,![tagStream ((choose arity (List.range n)).map data),List.replicate n true]⟩ := by
  rw [inputCode_tagStream,show 2*n+2=2*n+1+1 by omega]
  have h := read_eval n (tagStream ((choose arity (List.range n)).map data)) 0 1
  simpa only [List.replicate_zero,Nat.add_zero,eval,step,program] using h

end UnaryHead
end QuartetApprox
