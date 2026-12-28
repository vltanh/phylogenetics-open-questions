module
public import QuartetApprox.MachineAnchorTags
@[expose] public section
namespace QuartetApprox

def tagStream (values : List (Fin 3)) : List Bool := values.flatMap tagBits

@[simp] theorem tagStream_nil : tagStream []=[] := rfl
@[simp] theorem tagStream_cons (value : Fin 3) (values : List (Fin 3)) :
    tagStream (value::values)=tagBits value++tagStream values := by
  simp only [tagStream,List.flatMap_cons]
@[simp] theorem tagStream_append (a b : List (Fin 3)) :
    tagStream (a++b)=tagStream a++tagStream b := by
  simp only [tagStream,List.flatMap_append]
@[simp] theorem tagStream_length (values : List (Fin 3)) :
    (tagStream values).length=2*values.length := by
  induction values with
  | nil => rfl
  | cons value values ih => simp [ih,tagBits]; omega

inductive AnchorLookupState where
  | check
  | skipFirst
  | skipSecond
  | takeFirst
  | takeSecond (first : Bool)
  | emitFirst (value : Fin 3)
  | emitSecond (value : Fin 3)
  | halt
  deriving DecidableEq,Fintype

namespace AnchorLookup
open WordProgram

/-- Lookup a two-bit tag using an ordinary unary register index. The
controller advances over each preceding tag with two literal pops. -/
def program (position : Fin 4) : WordProgram 2 AnchorLookupState where
  start := .check
  code q := match q with
    | .check => .pop 1 .takeFirst .skipFirst .skipFirst
    | .skipFirst => .pop 0 .halt .skipSecond .skipSecond
    | .skipSecond => .pop 0 .halt .check .check
    | .takeFirst => .pop 0 .halt (.takeSecond false) (.takeSecond true)
    | .takeSecond first => .pop 0 .halt
        (.emitFirst (anchorInverse position (decodeTagBits first false)))
        (.emitFirst (anchorInverse position (decodeTagBits first true)))
    | .emitFirst value => .push 2 (decide (value=1)) (.emitSecond value)
    | .emitSecond value => .push 2 (decide (value=2)) .halt
    | .halt => .halt

theorem take_eval (position : Fin 4) (value : Fin 3) (rest acc : List Bool) :
    (program position).eval 5 ⟨.takeFirst,![tagBits value++rest,[],acc]⟩=
      some ⟨.halt,![rest,[],(tagBits (anchorInverse position value)).reverse++acc]⟩ := by
  fin_cases position <;> fin_cases value <;>
    simp [eval,step,program,tagBits,anchorInverse,decodeTagBits]

/-- The selected tag is translated exactly; the following stream is
untouched, the index is consumed, and the output accumulator is explicit. -/
theorem eval_lookup (position : Fin 4) (before after : List (Fin 3))
    (value : Fin 3) (acc : List Bool) :
    (program position).eval (3*before.length+6)
        ⟨.check,![tagStream (before++value::after),List.replicate before.length true,acc]⟩=
      some ⟨.halt,![tagStream after,[],(tagBits (anchorInverse position value)).reverse++acc]⟩ := by
  induction before with
  | nil =>
    simp only [List.length_nil,List.nil_append,List.replicate_zero]
    have hs : (program position).eval 6 ⟨.check,![tagStream (value::after),[],acc]⟩=
        (program position).eval 5 ⟨.takeFirst,![tagBits value++tagStream after,[],acc]⟩ := by
      simp [eval,step,program]
    exact hs.trans (take_eval position value _ acc)
  | cons x xs ih =>
    rw [show 3*(x::xs).length+6=(3*xs.length+6)+3 by simp; omega]
    have hs : (program position).eval ((3*xs.length+6)+3)
          ⟨.check,![tagStream ((x::xs)++value::after),List.replicate (x::xs).length true,acc]⟩=
        (program position).eval (3*xs.length+6)
          ⟨.check,![tagStream (xs++value::after),List.replicate xs.length true,acc]⟩ := by
      fin_cases x <;> simp [eval,step,program,tagBits,List.replicate_succ]
    exact hs.trans ih

end AnchorLookup
end QuartetApprox
