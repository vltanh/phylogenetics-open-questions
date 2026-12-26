module
public import QuartetApprox.TreeWordMask
@[expose] public section
namespace QuartetApprox

inductive TreeWordMaskTestState where
  | first | second (a : Bool) | third (a b : Bool) | finish (hit : Bool) | restore | halt
  deriving DecidableEq
instance : Fintype TreeWordMaskTestState where
  elems := {.first,.second false,.second true,.third false false,.third false true,
    .third true false,.third true true,.finish false,.finish true,.restore,.halt}
  complete q := by cases q with
    | second a => cases a <;> simp
    | third a b => cases a <;> cases b <;> simp
    | finish b => cases b <;> simp
    | _ => simp

namespace TreeWordMaskTest
open WordProgram
open TreeWordRelabel (unary)

def bitWord (b : Bool) : List Bool := if b then [true] else []

def program : WordProgram 14 TreeWordMaskTestState where
  start := .first
  code q := match q with
    | .first => .pop 5 (.second false) (.second true) (.second true)
    | .second a => .pop 6 (.third a false) (.third a true) (.third a true)
    | .third a b => .pop 7 (.finish (a && b)) (.finish false) (.finish false)
    | .finish hit => if hit then .push 14 true .halt else .push 0 false .restore
    | .restore => .pop 0 .halt .halt .halt
    | .halt => .halt

def resultRegisters (a b c : Bool) (r : RegisterFile 14) : RegisterFile 14 :=
  let cleared := Function.update (Function.update (Function.update r 5 []) 6 []) 7 []
  if a && b && !c then Function.update cleared 14 (true::r 14) else cleared

/-- Three literal presence tests clear the subtree counters and increment
the witness counter exactly for a clade containing the close pair alone. -/
theorem eval_test (a b c : Bool) (r : RegisterFile 14)
    (h5 : r 5=bitWord a) (h6 : r 6=bitWord b) (h7 : r 7=bitWord c) :
    program.eval 6 ⟨.first,r⟩=some ⟨.halt,resultRegisters a b c r⟩ := by
  cases a <;> cases b <;> cases c <;>
    simp [eval,step,program,bitWord,resultRegisters,h5,h6,h7,
      Function.update,Function.update_idem,Function.update_eq_self]
  all_goals
    funext j
    fin_cases j <;> simp_all [Function.update,bitWord]

theorem unary_count (t : Tree Nat) (unique : (labels t).Nodup) (x : Nat) :
    unary ((labels t).count x)=bitWord (decide (x∈labels t)) := by
  by_cases hx : x∈labels t
  · rw [List.count_eq_one_of_mem unique hx]
    simp [bitWord,hx,unary]
  · rw [List.count_eq_zero.mpr hx]
    simp [bitWord,hx,unary]

end TreeWordMaskTest
end QuartetApprox
