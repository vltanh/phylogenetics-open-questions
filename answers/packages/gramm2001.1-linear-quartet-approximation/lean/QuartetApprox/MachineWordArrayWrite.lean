module
public import QuartetApprox.MachineWordArrayWriteWalks
@[expose] public section
namespace QuartetApprox

theorem encodeWords_length_ge (words : List (List Bool)) : words.length ≤ (encodeWords words).length := by
  induction words with
  | nil => rfl
  | cons word words ih => simp only [encodeWords_cons,List.length_append,encodeWord_length,List.length_cons]; omega

namespace WordArrayWrite
open WordProgram

def writeClock (before after : List (List Bool)) (old new : List Bool) : Nat :=
  (2*(encodeWords before).length+before.length+1)+((2*old.length+1)+((3*new.length+2)+
    ((2*(encodeWords after).length+1)+((2*(encodeWords (before++new::after)).length+1)+1))))

/-- Exact array replacement in the original self-delimiting representation.
The index and replacement word are consumed and every private word is
empty on return. The unchanged prefix/suffix are proved bit for bit. -/
theorem eval_write (before after : List (List Bool)) (old new : List Bool) :
    program.eval (writeClock before after old new)
        ⟨.check,![encodeWords (before++old::after),List.replicate before.length true,new,[]]⟩=
      some ⟨.halt,![encodeWords (before++new::after),[],[],[]]⟩ := by
  unfold writeClock
  have hinput : encodeWords (before++old::after)=encodeWords before++(encodeWord old++encodeWords after) := by
    simp only [encodeWords_append,encodeWords_cons]
  rw [hinput,before_eval]
  simp only [List.append_nil]
  rw [skip_word_eval,replacement_eval,copy_rest_eval]
  have hacc : (encodeWords after).reverse++((encodeWord new).reverse++(encodeWords before).reverse)=
      (encodeWords (before++new::after)).reverse := by
    simp only [encodeWords_append,encodeWords_cons,List.reverse_append,List.append_assoc]
  rw [hacc]
  rw [show (2*(encodeWords (before++new::after)).length+1)+1=
      2*((encodeWords (before++new::after)).reverse).length+1+1 by simp <;> omega]
  rw [reverse_eval]
  simp only [List.reverse_reverse]
  rfl

theorem writeClock_linear (before after : List (List Bool)) (old new : List Bool) :
    writeClock before after old new ≤ 10*((encodeWords (before++old::after)).length+new.length+1) := by
  have hbefore := encodeWords_length_ge before
  simp only [writeClock,encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length]
  omega

/-- A convenient larger linear clock can be used independently of the
particular array decomposition. -/
theorem eval_write_linear (before after : List (List Bool)) (old new : List Bool) :
    program.eval (10*((encodeWords (before++old::after)).length+new.length+1))
        ⟨.check,![encodeWords (before++old::after),List.replicate before.length true,new,[]]⟩=
      some ⟨.halt,![encodeWords (before++new::after),[],[],[]]⟩ := by
  have he := eval_write before after old new
  have hb := writeClock_linear before after old new
  have hp := program.eval_add_fuel (writeClock before after old new)
    (10*((encodeWords (before++old::after)).length+new.length+1)-writeClock before after old new) _ _ he
  simpa only [Nat.add_sub_of_le hb] using hp

end WordArrayWrite
end QuartetApprox
