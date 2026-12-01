module
public import QuartetApprox.MachineWordLists
@[expose] public section
namespace QuartetApprox

inductive UnaryCompareState where
  | left
  | right
  | finishLeft
  | less
  | equal
  | greater
  deriving DecidableEq

instance : Fintype UnaryCompareState :=
  ⟨{.left,.right,.finishLeft,.less,.equal,.greater},by intro q; cases q <;> simp⟩

namespace UnaryCompare
open WordProgram

/-- Destructive unary comparison uses only two fixed word registers.
The finite terminal state carries the result for a caller to branch on. -/
def program : WordProgram 1 UnaryCompareState where
  start := .left
  code q := match q with
    | .left => .pop 0 .finishLeft .right .right
    | .right => .pop 1 .greater .left .left
    | .finishLeft => .pop 1 .equal .less .less
    | .less | .equal | .greater => .halt

def result (a b : Nat) : UnaryCompareState :=
  if a < b then .less else if b < a then .greater else .equal

theorem eval_compare (a b : Nat) :
    program.eval (2*min a b+3) ⟨.left,![List.replicate a true,List.replicate b true]⟩=
      some ⟨result a b,![List.replicate (a-b-1) true,List.replicate (b-a-1) true]⟩ := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [eval,step,program,result]
    | succ b => simp [eval,step,program,result,List.replicate_succ]
  | succ a ih =>
    cases b with
    | zero => simp [eval,step,program,result,List.replicate_succ]
    | succ b =>
      rw [show 2*min (a+1) (b+1)+3=(2*min a b+3)+2 by omega]
      have hs : program.eval ((2*min a b+3)+2)
          ⟨.left,![List.replicate (a+1) true,List.replicate (b+1) true]⟩=
          program.eval (2*min a b+3) ⟨.left,![List.replicate a true,List.replicate b true]⟩ := by
        simp [eval,step,program,List.replicate_succ]
      rw [hs,ih]
      simp [result]

end UnaryCompare
end QuartetApprox
