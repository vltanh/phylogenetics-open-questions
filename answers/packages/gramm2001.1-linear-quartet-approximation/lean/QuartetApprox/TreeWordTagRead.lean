module
public import QuartetApprox.TreeWordRouteLocal
@[expose] public section
namespace QuartetApprox.TreeWordTagRead
open WordProgram
variable {K : Nat}

abbrev State := Sum (Option Bool) (Fin 3)

/-- Read the original profile's literal two-bit tag into finite control. -/
def program (source : Fin (K+1)) : WordProgram K State where
  start := .inl none
  code q := match q with
    | .inl none => .pop source (.inr 0) (.inl (some false)) (.inl (some true))
    | .inl (some b) => .pop source (.inr 0) (.inr (decodeTagBits b false)) (.inr (decodeTagBits b true))
    | .inr _ => .halt

def decoded : State → Fin 3
  | .inr value => value
  | _ => 0

theorem eval_tag (source : Fin (K+1)) (value : Fin 3) (tail : List Bool) (r : RegisterFile K)
    (input : r source=tagBits value++tail) :
    (program source).eval 3 ⟨(program source).start,r⟩=
      some ⟨.inr value,Function.update r source tail⟩ := by
  fin_cases value <;> simp [eval,step,program,input,tagBits,decodeTagBits,Function.update_idem]

end QuartetApprox.TreeWordTagRead
