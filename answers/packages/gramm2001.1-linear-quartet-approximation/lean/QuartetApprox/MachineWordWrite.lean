module
public import QuartetApprox.MachineWordLists
@[expose] public section
namespace QuartetApprox

inductive WordWriteState where
  | delimiter
  | read
  | emit (b : Bool)
  | prefix
  | halt
  deriving DecidableEq,Fintype

namespace WordWrite
open WordProgram

/-- Prepend a self-delimiting word to an existing encoded list. The source
word is supplied in reverse order, as produced by the checked list parser. -/
def program : WordProgram 1 WordWriteState where
  start := .delimiter
  code q := match q with
    | .delimiter => .push 1 false .read
    | .read => .pop 0 .halt (.emit false) (.emit true)
    | .emit b => .push 1 b .prefix
    | .prefix => .push 1 true .read
    | .halt => .halt

theorem scan_eval (word acc : List Bool) (fuel : Nat) :
    program.eval (3*word.length+1+fuel) ⟨.read,![word,acc]⟩=
      program.eval fuel ⟨.halt,![[],word.reverse.flatMap (fun b => [true,b])++acc]⟩ := by
  induction word generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+1+fuel=(3*bs.length+1+fuel)+3 by simp; omega]
    have hs : program.eval ((3*bs.length+1+fuel)+3) ⟨.read,![(b::bs),acc]⟩=
        program.eval (3*bs.length+1+fuel) ⟨.read,![bs,true::b::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp [List.reverse_cons,List.flatMap_append,List.append_assoc]

theorem eval_write (word rest : List Bool) :
    program.eval (3*word.length+3) ⟨.delimiter,![word.reverse,rest]⟩=
      some ⟨.halt,![[],encodeWord word++rest]⟩ := by
  have hs : program.eval (3*word.length+3) ⟨.delimiter,![word.reverse,rest]⟩=
      program.eval (3*word.reverse.length+1+1) ⟨.read,![word.reverse,false::rest]⟩ := by
    rw [show 3*word.length+3=(3*word.reverse.length+1+1)+1 by simp [Nat.add_assoc]]
    simp [eval,step,program]
  rw [hs,scan_eval]
  simp only [List.reverse_reverse]
  simp [eval,step,program,encodeWord,List.append_assoc]

end WordWrite
end QuartetApprox
