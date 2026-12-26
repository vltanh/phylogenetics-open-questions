module
public import QuartetApprox.MachineWordCompare
@[expose] public section
namespace QuartetApprox

inductive WordArrayReadState where
  | check
  | skipRead
  | skipBit
  | takeRead
  | takeBit
  | emit (b : Bool)
  | halt
  deriving DecidableEq,Fintype

namespace WordArrayRead
open WordProgram

/-- Read a word-array entry using a unary index. The source register
retains exactly the suffix after that entry, while register2 gets its
reversed contents. No array-access instruction is assumed. -/
def program : WordProgram 2 WordArrayReadState where
  start := .check
  code q := match q with
    | .check => .pop 1 .takeRead .skipRead .skipRead
    | .skipRead => .pop 0 .halt .check .skipBit
    | .skipBit => .pop 0 .halt .skipRead .skipRead
    | .takeRead => .pop 0 .halt .halt .takeBit
    | .takeBit => .pop 0 .halt (.emit false) (.emit true)
    | .emit b => .push 2 b .takeRead
    | .halt => .halt

theorem skip_eval (word rest index acc : List Bool) (fuel : Nat) :
    program.eval (2*word.length+1+fuel) ⟨.skipRead,![encodeWord word++rest,index,acc]⟩=
      program.eval fuel ⟨.check,![rest,index,acc]⟩ := by
  induction word with
  | nil =>
    simp only [List.length_nil]
    rw [show 2*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+1+fuel=(2*bs.length+1+fuel)+2 by simp; omega]
    have hs : program.eval ((2*bs.length+1+fuel)+2)
          ⟨.skipRead,![encodeWord (b::bs)++rest,index,acc]⟩=
        program.eval (2*bs.length+1+fuel) ⟨.skipRead,![encodeWord bs++rest,index,acc]⟩ := by
      cases b <;> simp [eval,step,program]
    exact hs.trans ih

theorem take_eval (word rest index acc : List Bool) (fuel : Nat) :
    program.eval (3*word.length+1+fuel) ⟨.takeRead,![encodeWord word++rest,index,acc]⟩=
      program.eval fuel ⟨.halt,![rest,index,word.reverse++acc]⟩ := by
  induction word generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+1+fuel=(3*bs.length+1+fuel)+3 by simp; omega]
    have hs : program.eval ((3*bs.length+1+fuel)+3)
          ⟨.takeRead,![encodeWord (b::bs)++rest,index,acc]⟩=
        program.eval (3*bs.length+1+fuel) ⟨.takeRead,![encodeWord bs++rest,index,b::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

theorem eval_read (before after : List (List Bool)) (word acc : List Bool) :
    program.eval ((encodeWords before).length+before.length+3*word.length+3)
        ⟨.check,![encodeWords (before++word::after),List.replicate before.length true,acc]⟩=
      some ⟨.halt,![encodeWords after,[],word.reverse++acc]⟩ := by
  induction before with
  | nil =>
    simp only [encodeWords_nil,List.length_nil,List.nil_append,List.replicate_zero]
    have hs : program.eval (0+0+3*word.length+3)
          ⟨.check,![encodeWords (word::after),[],acc]⟩=
        program.eval (3*word.length+1+1) ⟨.takeRead,![encodeWord word++encodeWords after,[],acc]⟩ := by
      rw [show 0+0+3*word.length+3=(3*word.length+1+1)+1 by omega]
      simp [eval,step,program]
    rw [hs,take_eval]
    rfl
  | cons w ws ih =>
    let clock := (encodeWords ws).length+ws.length+3*word.length+3
    have hclock : (encodeWords (w::ws)).length+(w::ws).length+3*word.length+3=
        1+(2*w.length+1+clock) := by simp [clock]; omega
    rw [hclock]
    have hs : program.eval (1+(2*w.length+1+clock))
          ⟨.check,![encodeWords ((w::ws)++word::after),List.replicate (w::ws).length true,acc]⟩=
        program.eval (2*w.length+1+clock)
          ⟨.skipRead,![encodeWord w++encodeWords (ws++word::after),List.replicate ws.length true,acc]⟩ := by
      rw [Nat.add_comm 1]
      simp [eval,step,program,List.replicate_succ]
    rw [hs,skip_eval]
    exact ih

end WordArrayRead
end QuartetApprox
