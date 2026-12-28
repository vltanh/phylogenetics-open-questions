module
public import QuartetApprox.MinCutWordReadAt
@[expose] public section
namespace QuartetApprox.MinCut.Word.Count
open WordProgram

inductive State where
  | read | skip | emit | halt
  deriving DecidableEq

instance : Fintype State :=
  ⟨{.read,.skip,.emit,.halt},by intro q; cases q <;> simp⟩

/-- Count actual self-delimiting entries, skipping the data bit after each
escape bit. Delimiters inside word payloads are never counted as entries. -/
def program : WordProgram 1 State where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt .emit .skip
    | .skip => .pop 0 .halt .read .read
    | .emit => .push 1 true .read
    | .halt => .halt

theorem walk_word (word rest acc : List Bool) (fuel : Nat) :
    program.eval (2*word.length+2+fuel) ⟨.read,![encodeWord word++rest,acc]⟩=
      program.eval fuel ⟨.read,![rest,true::acc]⟩ := by
  induction word with
  | nil =>
    rw [show 2*([].length)+2+fuel=fuel+2 by simp; omega]
    simp [eval,step,program]
  | cons b bs ih =>
    rw [show 2*(b::bs).length+2+fuel=(2*bs.length+2+fuel)+2 by simp; omega]
    have first : program.eval ((2*bs.length+2+fuel)+2)
        ⟨.read,![encodeWord (b::bs)++rest,acc]⟩=
        program.eval (2*bs.length+2+fuel) ⟨.read,![encodeWord bs++rest,acc]⟩ := by
      cases b <;> simp [eval,step,program]
    exact first.trans ih

def clock : List (List Bool) → Nat
  | [] => 2
  | word::words => 2*word.length+2+clock words

theorem eval_words (words : List (List Bool)) (acc : List Bool) :
    program.eval (clock words) ⟨.read,![encodeWords words,acc]⟩=
      some ⟨.halt,![[],List.replicate words.length true++acc]⟩ := by
  induction words generalizing acc with
  | nil => simp [clock,eval,step,program]
  | cons word words ih =>
    rw [clock,encodeWords_cons,walk_word]
    simpa [List.replicate_add,List.append_assoc] using ih (true::acc)

theorem clock_linear (words : List (List Bool)) : clock words≤2*(encodeWords words).length+2 := by
  induction words with
  | nil => simp [clock]
  | cons word words ih =>
    simp only [clock,encodeWords_cons,List.length_append,encodeWord_length]
    omega

theorem eval_words_linear (words : List (List Bool)) :
    program.eval (2*(encodeWords words).length+2) ⟨.read,![encodeWords words,[]]⟩=
      some ⟨.halt,![[],List.replicate words.length true]⟩ := by
  have he := eval_words words []
  have bound := clock_linear words
  have hp := program.eval_add_fuel (clock words) (2*(encodeWords words).length+2-clock words) _ _ he
  simpa only [Nat.add_sub_of_le bound,List.append_nil] using hp

end QuartetApprox.MinCut.Word.Count
