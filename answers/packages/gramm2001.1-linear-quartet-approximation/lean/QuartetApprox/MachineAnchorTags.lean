module
public import QuartetApprox.MachineWordBounds
public import QuartetApprox.AnchorInput
@[expose] public section
namespace QuartetApprox

/-- The inverse of the source anchor-to-quartet permutation, as a literal
fixed finite table rather than a search over unbounded input data. -/
def anchorInverse (position : Fin 4) (value : Fin 3) : Fin 3 :=
  if position=0 then value
  else if position=1 then if value=0 then 0 else if value=1 then 2 else 1
  else if position=2 then if value=0 then 2 else if value=1 then 0 else 1
  else if value=0 then 2 else if value=1 then 1 else 0

@[simp] theorem anchorPermutation_inverse (position : Fin 4) (value : Fin 3) :
    anchorPermutation position (anchorInverse position value)=value := by
  fin_cases position <;> fin_cases value <;> rfl

theorem decodeAnchor_named (a b c d : Nat) (proper : [a,b,c,d].Nodup)
    (position : Fin 4) (value : Fin 3) :
    decodeAnchor [a,b,c,d] (![a,b,c,d] position) value=anchorInverse position value := by
  have hm : quartetAnchorMap [a,b,c,d] (![a,b,c,d] position)
      (anchorInverse position value)=value := by
    have h := named_anchor_maps a b c d proper (anchorInverse position value)
    fin_cases position
    · exact h.1.trans (anchorPermutation_inverse 0 value)
    · exact h.2.1.trans (anchorPermutation_inverse 1 value)
    · exact h.2.2.1.trans (anchorPermutation_inverse 2 value)
    · exact h.2.2.2.trans (anchorPermutation_inverse 3 value)
  have ha : (![a,b,c,d] position)∈[a,b,c,d] := by fin_cases position <;> simp
  have hd := decodeAnchor_map [a,b,c,d] rfl proper (![a,b,c,d] position) ha
    (anchorInverse position value)
  rw [hm] at hd
  exact hd

def tagBits (value : Fin 3) : List Bool := [decide (value=1),decide (value=2)]

def decodeTagBits (first second : Bool) : Fin 3 := if first then 1 else if second then 2 else 0

@[simp] theorem decodeTagBits_code (value : Fin 3) :
    decodeTagBits (decide (value=1)) (decide (value=2))=value := by
  fin_cases value <;> rfl

inductive AnchorTagState where
  | first
  | second (first : Bool)
  | emitFirst (value : Fin 3)
  | emitSecond (value : Fin 3)
  | halt
  deriving DecidableEq,Fintype

namespace AnchorTag
open WordProgram

/-- Decode one literal two-bit quartet tag and append the translated rooted
tag to a reversed output accumulator. All table choices are finite control. -/
def program (position : Fin 4) : WordProgram 1 AnchorTagState where
  start := .first
  code q := match q with
    | .first => .pop 0 .halt (.second false) (.second true)
    | .second first => .pop 0 .halt
        (.emitFirst (anchorInverse position (decodeTagBits first false)))
        (.emitFirst (anchorInverse position (decodeTagBits first true)))
    | .emitFirst value => .push 1 (decide (value=1)) (.emitSecond value)
    | .emitSecond value => .push 1 (decide (value=2)) .halt
    | .halt => .halt

theorem eval_tag (position : Fin 4) (value : Fin 3) (rest acc : List Bool) :
    (program position).eval 5 ⟨.first,![tagBits value++rest,acc]⟩=
      some ⟨.halt,![rest,(tagBits (anchorInverse position value)).reverse++acc]⟩ := by
  fin_cases position <;> fin_cases value <;>
    simp [eval,step,program,tagBits,anchorInverse,decodeTagBits]

end AnchorTag
end QuartetApprox
