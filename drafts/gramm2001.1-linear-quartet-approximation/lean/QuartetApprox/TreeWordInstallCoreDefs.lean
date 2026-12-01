module
public import QuartetApprox.TreeWordInstallMarker
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Core
open WordProgram

inductive State where
  | outer | forkEmit | leaf | positiveHead | positiveRead | positiveBit | positiveTerm
  | marker (q : Control Marker.program) | markerRet | halt
  deriving Fintype

def program : WordProgram 4 State where
  start := .outer
  code q := match q with
    | .outer => .pop 0 .halt .forkEmit .leaf
    | .forkEmit => .push 2 false .outer
    | .leaf => .pop 0 .halt (.marker Marker.program.start) .positiveHead
    | .positiveHead => .push 2 true .positiveRead
    | .positiveRead => .pop 0 .halt .positiveTerm .positiveBit
    | .positiveBit => .push 2 true .positiveRead
    | .positiveTerm => .push 2 false .outer
    | .marker q => match Marker.program.code q with
      | .halt => .push 0 false .markerRet
      | cmd => cmd.mapState .marker
    | .markerRet => .pop 0 .outer .outer .outer
    | .halt => .halt

def advance (tail acc : List Bool) (r : RegisterFile 4) : RegisterFile 4 :=
  Function.update (Function.update r (0 : Fin 5) tail) (2 : Fin 5) acc

def clock (S : Nat) : Tree Nat → Nat
  | .tip 0 => 20*(S+1)
  | .tip (x+1) => 2*x+5
  | .fork l r => 2+clock S l+clock S r

theorem clock_bound (S : Nat) (t : Tree Nat) : clock S t≤20*(S+1)*(outputCode t).length := by
  induction t with
  | tip x =>
    cases x with
    | zero => simp only [clock,outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]; omega
    | succ x =>
      have scalar : 3≤20*(S+1) := by omega
      have h := Nat.mul_le_mul_right (x+3) scalar
      simp only [clock,outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
      nlinarith
  | fork l r ihl ihr =>
    simp only [clock,outputCode,List.length_cons,List.length_append]
    calc
      _ ≤ 2+20*(S+1)*(outputCode l).length+20*(S+1)*(outputCode r).length := by omega
      _ ≤ 20*(S+1)+20*(S+1)*(outputCode l).length+20*(S+1)*(outputCode r).length := by omega
      _ = _ := by ring

theorem marker_call (fuel : Nat) (r : RegisterFile 4) (last : WordConfig 4 (Control Marker.program))
    (exec : Marker.program.eval fuel ⟨Marker.program.start,r⟩=some last) :
    ∃ cost,cost≤fuel+1 ∧ ∀ future,program.eval (cost+future) ⟨.marker Marker.program.start,r⟩=
      program.eval future ⟨.outer,last.registers⟩ := by
  exact subroutine_eval Marker.program program State.marker .markerRet .outer 0
    (by intro q; simp only [program]; cases Marker.program.code q <;> rfl) rfl fuel _ _ exec

theorem eval_empty (r : RegisterFile 4) (empty : r 0=[]) : program.eval 2 ⟨.outer,r⟩=some ⟨.halt,r⟩ := by
  simp [eval,step,program,empty]

end QuartetApprox.TreeWordInstall.Core
