module
public import QuartetApprox.MinCutWordProblem
public import QuartetApprox.MachineWordRuns
@[expose] public section
namespace QuartetApprox.MinCut.Word.BackendMachine
open WordProgram

/-- The checked intermediate evaluator starts on the literal original input
word and its only designated output is the literal word in register zero. -/
theorem run_of_runs {K : Nat} {Q : Type} (P : WordProgram K Q)
    (input out : List Bool) (budget : Nat)
    (run : P.Runs budget (initialRegisters input) (fun r => r 0=out)) :
    P.run budget (P.initialConfig input)=some out := by
  obtain ⟨final,he,output⟩ := run
  rw [run_eq_eval,initialConfig,he,Option.map_some,output]

/-- Compile an actual polynomial word-program execution into the unchanged
finite-control tape Machine, including exact input and output placement. -/
theorem executes_of_runs {K : Nat} {Q : Type} [Fintype Q]
    (P : WordProgram K Q) (input out : List Bool) (C d : Nat)
    (run : P.Runs (C*(input.length+1)^d) (initialRegisters input) (fun r => r 0=out)) :
    QuartetApprox.executes P.machine input out (compilerConstant K C*(input.length+1)^(2*d+2)) := by
  exact executes_poly P input out C d (run_of_runs P input out _ run)

/-- Preserve the exact original local problem and its certified tree while
compiling the given actual 64-register program. This lemma introduces no
algorithm or solver assumption beyond the supplied concrete execution. -/
theorem solution_executes {Q : Type} [Fintype Q] (P : WordProgram 63 Q)
    (C d : Nat) (p : Problem)
    (run : ∃ t : Tree Nat,p.Solution t ∧
      P.Runs (C*(p.wire.length+1)^d) (initialRegisters p.wire) (fun r => r 0=outputCode t)) :
    ∃ t : Tree Nat,p.Solution t ∧
      QuartetApprox.executes P.machine p.wire (outputCode t)
        (compilerConstant 63 C*(p.wire.length+1)^(2*d+2)) := by
  obtain ⟨t,solution,execution⟩ := run
  exact ⟨t,solution,executes_of_runs P p.wire (outputCode t) C d execution⟩

/-- One fixed concrete word program gives one fixed original Machine for
all valid local problems. The compiler preserves the same solution tree,
the exact literal wire and the exact original preorder output code. -/
theorem uniform_backend_explicit {Q : Type} [Fintype Q] (P : WordProgram 63 Q)
    (C d : Nat)
    (run : ∀ p : Problem,p.Valid → ∃ t : Tree Nat,p.Solution t ∧
      P.Runs (C*(p.wire.length+1)^d) (initialRegisters p.wire) (fun r => r 0=outputCode t)) :
    ∀ p : Problem,p.Valid → ∃ t : Tree Nat,p.Solution t ∧
      QuartetApprox.executes P.machine p.wire (outputCode t)
        (compilerConstant 63 C*(p.wire.length+1)^(2*d+2)) := by
  intro p valid
  exact solution_executes P C d p (run p valid)

theorem uniform_backend {Q : Type} [Fintype Q] (P : WordProgram 63 Q)
    (C d : Nat)
    (run : ∀ p : Problem,p.Valid → ∃ t : Tree Nat,p.Solution t ∧
      P.Runs (C*(p.wire.length+1)^d) (initialRegisters p.wire) (fun r => r 0=outputCode t)) :
    ∃ M : Machine,∃ C' d' : Nat,∀ p : Problem,p.Valid → ∃ t : Tree Nat,p.Solution t ∧
      QuartetApprox.executes M p.wire (outputCode t) (C'*(p.wire.length+1)^d') := by
  exact ⟨P.machine,compilerConstant 63 C,2*d+2,uniform_backend_explicit P C d run⟩

/-- The explicit machine coefficient for this fixed 64-register backend. -/
theorem backend_constant (C : Nat) : compilerConstant 63 C=8*(C+1)*(C+67) := by
  simp only [compilerConstant]
  congr 1
  omega

end QuartetApprox.MinCut.Word.BackendMachine
