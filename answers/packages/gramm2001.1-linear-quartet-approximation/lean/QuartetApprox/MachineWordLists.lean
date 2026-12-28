module
public import QuartetApprox.MachineWordCopy
@[expose] public section
namespace QuartetApprox

/-- A self-delimiting bit-word format: each data bit has a true prefix and
a false bit terminates the word. Empty words and lists remain distinct. -/
def encodeWord (word : List Bool) : List Bool := word.flatMap (fun b => [true,b])++[false]

def encodeWords (words : List (List Bool)) : List Bool := words.flatMap encodeWord

@[simp] theorem encodeWord_nil : encodeWord []=[false] := rfl
@[simp] theorem encodeWord_cons (b : Bool) (word : List Bool) :
    encodeWord (b::word)=true::b::encodeWord word := rfl
@[simp] theorem encodeWord_length (word : List Bool) : (encodeWord word).length=2*word.length+1 := by
  induction word with
  | nil => rfl
  | cons b bs ih => simp only [encodeWord_cons,List.length_cons,ih]; omega
@[simp] theorem encodeWords_nil : encodeWords []=[] := rfl
@[simp] theorem encodeWords_cons (word : List Bool) (words : List (List Bool)) :
    encodeWords (word::words)=encodeWord word++encodeWords words := by
  simp only [encodeWords,List.flatMap_cons]
@[simp] theorem encodeWords_append (a b : List (List Bool)) :
    encodeWords (a++b)=encodeWords a++encodeWords b := by
  simp only [encodeWords,List.flatMap_append]

@[simp] theorem update_vector2_0 (a b x : List Bool) :
    Function.update ![a,b] (0 : Fin 2) x=![x,b] := by
  funext i
  fin_cases i <;> simp
@[simp] theorem update_vector2_1 (a b x : List Bool) :
    Function.update ![a,b] (1 : Fin 2) x=![a,x] := by
  funext i
  fin_cases i <;> simp

inductive WordReadState where
  | read
  | bit
  | emit (b : Bool)
  | halt
  deriving DecidableEq,Fintype

namespace WordRead
open WordProgram

/-- Pop one encoded word from register0 into reversed order in register1.
The suffix, including all later words, is preserved exactly. -/
def program : WordProgram 1 WordReadState where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt .halt .bit
    | .bit => .pop 0 .halt (.emit false) (.emit true)
    | .emit b => .push 1 b .read
    | .halt => .halt

theorem read_eval (word rest acc : List Bool) (fuel : Nat) :
    program.eval (3*word.length+1+fuel) ⟨.read,![encodeWord word++rest,acc]⟩=
      program.eval fuel ⟨.halt,![rest,word.reverse++acc]⟩ := by
  induction word generalizing acc with
  | nil =>
    simp only [List.length_nil]
    rw [show 3*(0:Nat)+1+fuel=fuel+1 by omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 3*(b::bs).length+1+fuel=(3*bs.length+1+fuel)+3 by simp; omega]
    have hs : program.eval ((3*bs.length+1+fuel)+3) ⟨.read,![encodeWord (b::bs)++rest,acc]⟩=
        program.eval (3*bs.length+1+fuel) ⟨.read,![encodeWord bs++rest,b::acc]⟩ := by
      cases b <;> simp [eval,step,program]
    rw [hs,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

theorem eval_read (word rest : List Bool) :
    program.eval (3*word.length+2) ⟨.read,![encodeWord word++rest,[]]⟩=
      some ⟨.halt,![rest,word.reverse]⟩ := by
  rw [show 3*word.length+2=3*word.length+1+1 by omega,read_eval]
  simp only [List.append_nil]
  rfl

end WordRead
end QuartetApprox
