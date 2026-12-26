module
public import QuartetApprox.TreeWordSkip
public import QuartetApprox.MachineWordCompare
@[expose] public section
namespace QuartetApprox

inductive TreeWordLeafState where | read | emit | halt
  deriving DecidableEq

instance : Fintype TreeWordLeafState where
  elems := {.read,.emit,.halt}
  complete q := by cases q <;> simp

namespace TreeWordLeaf
open WordProgram
open TreeWordRelabel (unary unary_zero unary_succ unary_length unary_cons_append)

/-- Read one original unary leaf-label field and preserve the exact suffix. -/
def program : WordProgram 1 TreeWordLeafState where
  start := .read
  code q := match q with
    | .read => .pop 0 .halt .halt .emit
    | .emit => .push 1 true .read
    | .halt => .halt

theorem scan_eval (x : Nat) (tail acc : List Bool) (future : Nat) :
    program.eval (2*x+1+future) ⟨.read,![(unary x++false::tail),acc]⟩=
      program.eval future ⟨.halt,![tail,unary x++acc]⟩ := by
  induction x generalizing acc with
  | zero =>
    simp only [unary_zero,List.nil_append]
    rw [show 2*(0:Nat)+1+future=future+1 by omega]
    simp [eval,step,program]
  | succ x ih =>
    rw [show 2*(x+1)+1+future=(2*x+1+future)+2 by omega]
    have hs : program.eval ((2*x+1+future)+2) ⟨.read,![(unary (x+1)++false::tail),acc]⟩=
        program.eval (2*x+1+future) ⟨.read,![(unary x++false::tail),true::acc]⟩ := by
      simp [eval,step,program,unary_succ]
    rw [hs,ih]
    simp only [unary_succ,List.cons_append,unary_cons_append]

theorem eval_read (x : Nat) (tail : List Bool) :
    program.eval (2*x+2) ⟨.read,![(unary x++false::tail),[]]⟩=some ⟨.halt,![tail,unary x]⟩ := by
  rw [show 2*x+2=2*x+1+1 by omega,scan_eval]
  simp only [List.append_nil]
  rfl

theorem eval_read_frame {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (frame : RegisterFile K) (x : Nat) (tail : List Bool) :
    (program.mapRegisters slot).eval (2*x+2)
      ((⟨.read,![(unary x++false::tail),[]]⟩ : WordConfig 1 TreeWordLeafState).mapRegisters slot frame)=
      some ((⟨.halt,![tail,unary x]⟩ : WordConfig 1 TreeWordLeafState).mapRegisters slot frame) := by
  rw [eval_mapRegisters program slot hi frame,eval_read]
  rfl

theorem eval_read_saved {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) (x : Nat) (tail : List Bool)
    (input : r (slot 0)=unary x++false::tail) (empty : r (slot 1)=[]) :
    (program.mapRegisters slot).eval (2*x+2) ⟨.read,r⟩=
      some ⟨.halt,Function.update (Function.update r (slot 0) tail) (slot 1) (unary x)⟩ := by
  let initial : RegisterFile 1 := ![(unary x++false::tail),[]]
  have hsmall : initial=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact input.symm
    · exact empty.symm
  have hembed : Function.extend slot initial r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hfinal : Function.extend slot ![tail,unary x] r=
      Function.update (Function.update r (slot 0) tail) (slot 1) (unary x) := by
    have hs : (![tail,unary x] : RegisterFile 1)=Function.update (Function.update initial 0 tail) 1 (unary x) := by
      funext i
      fin_cases i <;> simp [initial,Function.update]
    rw [hs,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
  have h := eval_read_frame slot hi r x tail
  simpa only [WordConfig.mapRegisters,← show initial=![(unary x++false::tail),[]] from rfl,hembed,hfinal] using h

end TreeWordLeaf
end QuartetApprox
