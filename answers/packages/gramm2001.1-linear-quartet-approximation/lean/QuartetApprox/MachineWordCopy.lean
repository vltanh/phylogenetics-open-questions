module
public import QuartetApprox.MachineWordPrimitives
public import QuartetApprox.MachineWordRegisters
@[expose] public section
namespace QuartetApprox

@[simp] theorem update_vector3_0 (a b c x : List Bool) :
    Function.update ![a,b,c] (0 : Fin 3) x=![x,b,c] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector3_1 (a b c x : List Bool) :
    Function.update ![a,b,c] (1 : Fin 3) x=![a,x,c] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector3_2 (a b c x : List Bool) :
    Function.update ![a,b,c] (2 : Fin 3) x=![a,b,x] := by
  funext i
  fin_cases i <;> simp

inductive WordCopyState where
  | read
  | emitFirst (b : Bool)
  | emitSecond (b : Bool)
  | restore
  | restoreEmit (b : Bool)
  | finish
  | finishEmit (b : Bool)
  | halt
  deriving DecidableEq,Fintype

namespace WordCopy
open WordProgram

/-- Copy register0 to empty register1 using empty register2, and restore
the complete source. This contains no copy primitive. -/
def program : WordProgram 2 WordCopyState where
  start := .read
  code q := match q with
    | .read => .pop 0 .restore (.emitFirst false) (.emitFirst true)
    | .emitFirst b => .push 1 b (.emitSecond b)
    | .emitSecond b => .push 2 b .read
    | .restore => .pop 1 .finish (.restoreEmit false) (.restoreEmit true)
    | .restoreEmit b => .push 0 b .restore
    | .finish => .pop 2 .halt (.finishEmit false) (.finishEmit true)
    | .finishEmit b => .push 1 b .finish
    | .halt => .halt

theorem scan_eval (word first second : List Bool) (fuel : Nat) :
    program.eval (3*word.length+1+fuel) ⟨.read,![word,first,second]⟩=
      program.eval fuel ⟨.restore,![[],word.reverse++first,word.reverse++second]⟩ := by
  induction word generalizing first second with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+1+fuel=(3*bs.length+1+fuel)+3 by simp; omega]
    have hs : program.eval ((3*bs.length+1+fuel)+3) ⟨.read,![(b::bs),first,second]⟩=
        program.eval (3*bs.length+1+fuel) ⟨.read,![bs,b::first,b::second]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

theorem restore_eval (word second : List Bool) (fuel : Nat) :
    program.eval (2*word.length+1+fuel) ⟨.restore,![[],word,second]⟩=
      program.eval fuel ⟨.finish,![word.reverse,[],second]⟩ := by
  have h := reverse_eval program .restore .finish (.restoreEmit false) (.restoreEmit true)
    1 0 (by decide) rfl rfl rfl word ![[],word,second] rfl fuel
  simpa [Function.update] using h

theorem finish_eval (word first : List Bool) (fuel : Nat) :
    program.eval (2*word.length+1+fuel) ⟨.finish,![first,[],word]⟩=
      program.eval fuel ⟨.halt,![first,word.reverse,[]]⟩ := by
  have h := reverse_eval program .finish .halt (.finishEmit false) (.finishEmit true)
    2 1 (by decide) rfl rfl rfl word ![first,[],word] rfl fuel
  simpa [Function.update] using h

theorem eval_copy (word : List Bool) :
    program.eval (7*word.length+4) ⟨.read,![word,[],[]]⟩=
      some ⟨.halt,![word,word,[]]⟩ := by
  rw [show 7*word.length+4=3*word.length+1+(2*word.length+1+(2*word.length+1+1)) by omega,
    scan_eval]
  simp only [List.append_nil]
  rw [show 2*word.length+1+(2*word.length+1+1)=
    2*word.reverse.length+1+(2*word.length+1+1) by simp,restore_eval]
  simp only [List.reverse_reverse]
  rw [show 2*word.length+1+1=2*word.reverse.length+1+1 by simp,finish_eval]
  simp only [List.reverse_reverse]
  rfl

theorem eval_copy_frame {K : Nat} (slot : Fin 3 → Fin (K+1))
    (hi : Function.Injective slot) (frame : RegisterFile K) (word : List Bool) :
    (program.mapRegisters slot).eval (7*word.length+4)
        ((⟨.read,![word,[],[]]⟩ : WordConfig 2 WordCopyState).mapRegisters slot frame)=
      some ((⟨.halt,![word,word,[]]⟩ : WordConfig 2 WordCopyState).mapRegisters slot frame) := by
  rw [eval_mapRegisters _ slot hi frame,eval_copy]
  rfl

end WordCopy
end QuartetApprox
