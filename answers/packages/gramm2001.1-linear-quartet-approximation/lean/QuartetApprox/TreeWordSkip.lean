module
public import QuartetApprox.TreeWordRelabel
public import QuartetApprox.MachineWordLists
@[expose] public section
namespace QuartetApprox

inductive TreeWordSkipState where
  | start | node | fork | label | decrement | check | restore | halt
  deriving DecidableEq

instance : Fintype TreeWordSkipState where
  elems := {.start,.node,.fork,.label,.decrement,.check,.restore,.halt}
  complete q := by cases q <;> simp

namespace TreeWordSkip
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ unary_length)

/-- A pending-slot counter parses exactly one literal preorder subtree. -/
def program : WordProgram 1 TreeWordSkipState where
  start := .start
  code q := match q with
    | .start => .push 1 true .node
    | .node => .pop 0 .halt .fork .label
    | .fork => .push 1 true .node
    | .label => .pop 0 .halt .decrement .label
    | .decrement => .pop 1 .halt .check .check
    | .check => .pop 1 .halt .restore .restore
    | .restore => .push 1 true .node
    | .halt => .halt

def clock : Tree Nat → Nat
  | .tip x => x+3
  | .fork l r => clock l+clock r+4

theorem label_eval (x : Nat) (tail pending : List Bool) (future : Nat) :
    program.eval (x+1+future) ⟨.label,![(unary x++false::tail),pending]⟩=
      program.eval future ⟨.decrement,![tail,pending]⟩ := by
  induction x with
  | zero =>
    simp only [unary_zero,List.nil_append]
    rw [show (0:Nat)+1+future=future+1 by omega]
    simp [eval,step,program]
  | succ x ih =>
    rw [show (x+1)+1+future=(x+1+future)+1 by omega]
    simpa [unary_succ,eval,step,program] using ih

theorem check_nonempty (p : Nat) (tail : List Bool) (future : Nat) :
    program.eval (future+2) ⟨.check,![tail,unary (p+1)]⟩=
      program.eval future ⟨.node,![tail,unary (p+1)]⟩ := by
  simp [eval,step,program,unary_succ]

/-- The actual parser consumes exactly the serialized subtree and decrements
the pending-slot count by one, leaving the caller's suffix untouched. -/
theorem tree_eval (t : Tree Nat) (p : Nat) (tail : List Bool) (future : Nat) :
    program.eval (clock t+future) ⟨.node,![(outputCode t++tail),unary (p+1)]⟩=
      program.eval future ⟨.check,![tail,unary p]⟩ := by
  induction t generalizing p tail future with
  | tip x =>
    rw [show clock (.tip x)+future=(x+1+(future+1))+1 by simp only [clock]; omega]
    have hstart : program.eval ((x+1+(future+1))+1) ⟨.node,![(outputCode (.tip x)++tail),unary (p+1)]⟩=
        program.eval (x+1+(future+1)) ⟨.label,![(unary x++false::tail),unary (p+1)]⟩ := by
      simp [eval,step,program,outputCode,TreeWordRelabel.unary,List.append_assoc]
    rw [hstart,label_eval]
    simp [eval,step,program,unary_succ]
  | fork l r hl hr =>
    rw [show clock (.fork l r)+future=(clock l+((clock r+future)+2))+2 by simp only [clock]; omega]
    have hstart : program.eval ((clock l+((clock r+future)+2))+2)
        ⟨.node,![(outputCode (.fork l r)++tail),unary (p+1)]⟩=
        program.eval (clock l+((clock r+future)+2))
          ⟨.node,![(outputCode l++(outputCode r++tail)),unary ((p+1)+1)]⟩ := by
      simp [eval,step,program,outputCode,unary_succ,List.append_assoc]
    rw [hstart,hl (p+1) (outputCode r++tail) ((clock r+future)+2),check_nonempty,
      hr p tail future]

theorem clock_bound (t : Tree Nat) : clock t≤4*(outputCode t).length := by
  induction t with
  | tip x => simp only [clock,outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]; omega
  | fork l r hl hr => simp only [clock,outputCode,List.length_cons,List.length_append]; omega

theorem eval_skip (t : Tree Nat) (tail : List Bool) :
    program.eval (clock t+3) ⟨.start,![(outputCode t++tail),[]]⟩=some ⟨.halt,![tail,[]]⟩ := by
  rw [show clock t+3=(clock t+2)+1 by omega]
  have hstart : program.eval ((clock t+2)+1) ⟨.start,![(outputCode t++tail),[]]⟩=
      program.eval (clock t+2) ⟨.node,![(outputCode t++tail),unary (0+1)]⟩ := by
    simp [eval,step,program,unary_succ]
  rw [hstart,tree_eval t 0 tail 2]
  simp [eval,step,program]

end TreeWordSkip
end QuartetApprox
