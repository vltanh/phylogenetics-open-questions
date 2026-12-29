module
public import QuartetApprox.MachineCompilerRuntime
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat} {Q : Type}

def initialRegisters (input : List Bool) : RegisterFile K := fun i => if i=0 then input else []

def initialConfig (P : WordProgram K Q) (input : List Bool) : WordConfig K Q :=
  ⟨P.start,initialRegisters input⟩

theorem initialWords (input : List Bool) :
    List.ofFn (initialRegisters (K := K) input)=input::List.replicate K [] := by
  simp [List.ofFn_succ,initialRegisters]

@[simp] theorem registerTape_empty_replicate (n : Nat) :
    registerTape (List.replicate n [])=List.replicate n Symbol.blank := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,registerTape,List.map_nil,List.nil_append,ih]

@[simp] theorem initialTape (input : List Bool) :
    registerFileTape (initialRegisters (K := K) input)=
      input.map Symbol.bit++List.replicate (K+1) Symbol.blank := by
  rw [registerFileTape,initialWords,registerTape,registerTape_empty_replicate,List.replicate_succ]

@[simp] theorem initialTape_length (input : List Bool) :
    (registerFileTape (initialRegisters (K := K) input)).length=input.length+(K+1) := by
  rw [initialTape,List.length_append,List.length_map,List.length_replicate]

/-- The explicit register-file framing consists only of trailing implicit
blanks, so the simulation begins on the literal original input tape. -/
theorem simulate_input (P : WordProgram K Q) (input out : List Bool) (fuel : Nat)
    (h : P.run fuel (P.initialConfig input)=some out) :
    P.tapeControl.run (compileClock fuel (input.length+(K+1)))
      ⟨.normal (.main P.start),[],(input.map Symbol.bit).headD .blank,(input.map Symbol.bit).tail⟩=some out := by
  have hs := simulate P fuel (P.initialConfig input) out h
  simp only [initialConfig,tapeCfg,initialTape,List.length_append,List.length_map,List.length_replicate] at hs
  let budget := compileClock fuel (input.length+(K+1))
  change P.tapeControl.run budget _=some out
  cases input with
  | nil =>
    simp only [List.map_nil,List.nil_append,List.replicate_succ,List.headD_cons,List.tail_cons] at hs
    have hp := FiniteControl.right_blank_padding P.tapeControl budget (.normal (.main P.start)) [] .blank [] K
    simp only [List.nil_append] at hp
    simpa only [List.map_nil,List.nil_append,List.replicate_succ,List.headD_cons,List.tail_cons,
      List.headD_nil,List.tail_nil] using hp.symm.trans hs
  | cons b bs =>
    simp only [List.map_cons,List.cons_append,List.headD_cons,List.tail_cons] at hs
    have hp := FiniteControl.right_blank_padding P.tapeControl budget (.normal (.main P.start)) [] (.bit b)
      (bs.map Symbol.bit) (K+1)
    simpa only [List.map_cons,List.cons_append,List.headD_cons,List.tail_cons] using hp.symm.trans hs

/-- A finite word program compiles into the unchanged original Machine.
This theorem includes literal input placement, output extraction and fuel. -/
theorem executes [Fintype Q] (P : WordProgram K Q) (input out : List Bool) (fuel : Nat)
    (h : P.run fuel (P.initialConfig input)=some out) :
    QuartetApprox.executes P.machine input out (compileClock fuel (input.length+(K+1))) := by
  apply FiniteControl.executes_of_run
  exact simulate_input P input out fuel h

end QuartetApprox.WordProgram
