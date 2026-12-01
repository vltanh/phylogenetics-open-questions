module
public import QuartetApprox.TreeWordProfileData
public import QuartetApprox.TreeWordLocalWireFrame
@[expose] public section
namespace QuartetApprox.TreeWordProfileMatch
open WordProgram TreeWordScoreGuard
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def currentSlots : Fin 3 → Fin 32 := ![1,2,3]
def targetSlots : Fin 3 → Fin 32 := ![12,13,14]
structure Environment (S : Nat) (values target : Fin 3 → Nat) (reference : Registers) : Prop where
  current : ∀ i,reference (currentSlots i)=unary (values i)
  wanted : ∀ i,reference (targetSlots i)=unary (target i)
  currentBound : ∀ i,values i ≤ S
  targetBound : ∀ i,target i ≤ S

def emitProgram (value : Fin 3) : WordProgram 31 (Fin 3) :=
  TreeWordConstant.program [decide (value=2),decide (value=1)] 20
def third (value : Fin 3) := compareGuard (comparisonSlots 3 14) .eq (emitProgram value) (haltProgram 31)
def second (value : Fin 3) := compareGuard (comparisonSlots 2 13) .eq (third value) (haltProgram 31)
def program (value : Fin 3) := compareGuard (comparisonSlots 1 12) .eq (second value) (haltProgram 31)

theorem current_code (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : Environment S values target reference) (h : Good S reference r) (i : Fin 3) :
    r (currentSlots i)=unary (values i) := by
  exact (h.1 _ (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (env.current i)
theorem target_code (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : Environment S values target reference) (h : Good S reference r) (i : Fin 3) :
    r (targetSlots i)=unary (target i) := by
  exact (h.1 _ (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)).trans (env.wanted i)

theorem emit_runs (S : Nat) (reference r : Registers) (h : Good S reference r) (value : Fin 3) :
    (emitProgram value).Runs 3 r
      (Result S reference (reference 18) ((tagBits value).reverse++reference 20)) := by
  have he := TreeWordConstant.eval_prepend [decide (value=2),decide (value=1)] (20 : Fin 32) r
  have h18 := h.1 18 (by decide) (by decide) (by decide)
  have h20 := h.1 20 (by decide) (by decide) (by decide)
  have hreg : Function.update r 20 ([decide (value=2),decide (value=1)]++r 20)=
      withIO r (reference 18) ((tagBits value).reverse++reference 20) := by
    rw [← h18,← h20]
    simp [withIO,tagBits]
  rw [hreg] at he
  refine ⟨⟨0,withIO r (reference 18) ((tagBits value).reverse++reference 20)⟩,?_,
    withIO_good S reference r _ _ h⟩
  exact he

theorem third_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : Environment S values target reference) (h : Good S reference r) (value : Fin 3) :
    (third value).Runs (26*(S+1)+3) r
      (Result S reference (reference 18)
        (if values 2=target 2 then (tagBits value).reverse++reference 20 else reference 20)) := by
  refine guard_runs S (values 2) (target 2) 3 14 (by decide) reference r h
    (current_code S values target reference r env h 2) (target_code S values target reference r env h 2)
    (env.currentBound 2) (env.targetBound 2) .eq _ _ 3 _ ?_ ?_
  · intro hf r' hg
    have eq := (compareTerminal_eq _ _ _).mp hf
    simpa only [eq,ite_true] using emit_runs S reference r' hg value
  · intro hf r' hg
    have neq : values 2≠target 2 := fun eq => hf ((compareTerminal_eq _ _ _).mpr eq)
    simpa only [neq,ite_false] using halt_runs S reference r' hg 3 (by omega)

theorem second_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : Environment S values target reference) (h : Good S reference r) (value : Fin 3) :
    (second value).Runs (26*(S+1)+(26*(S+1)+3)) r
      (Result S reference (reference 18)
        (if values 1=target 1 ∧ values 2=target 2 then (tagBits value).reverse++reference 20 else reference 20)) := by
  refine guard_runs S (values 1) (target 1) 2 13 (by decide) reference r h
    (current_code S values target reference r env h 1) (target_code S values target reference r env h 1)
    (env.currentBound 1) (env.targetBound 1) .eq _ _ (26*(S+1)+3) _ ?_ ?_
  · intro hf r' hg
    have eq := (compareTerminal_eq _ _ _).mp hf
    simpa only [eq,true_and] using third_runs S values target reference r' env hg value
  · intro hf r' hg
    have neq : values 1≠target 1 := fun eq => hf ((compareTerminal_eq _ _ _).mpr eq)
    simpa only [neq,false_and,ite_false] using halt_runs S reference r' hg (26*(S+1)+3) (by omega)

theorem match_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : Environment S values target reference) (h : Good S reference r) (value : Fin 3) :
    (program value).Runs (100*(S+1)) r
      (Result S reference (reference 18)
        (if values 0=target 0 ∧ values 1=target 1 ∧ values 2=target 2 then
          (tagBits value).reverse++reference 20 else reference 20)) := by
  have hr : (program value).Runs (26*(S+1)+(26*(S+1)+(26*(S+1)+3))) r
      (Result S reference (reference 18)
        (if values 0=target 0 ∧ values 1=target 1 ∧ values 2=target 2 then
          (tagBits value).reverse++reference 20 else reference 20)) := by
    refine guard_runs S (values 0) (target 0) 1 12 (by decide) reference r h
      (current_code S values target reference r env h 0) (target_code S values target reference r env h 0)
      (env.currentBound 0) (env.targetBound 0) .eq _ _ (26*(S+1)+(26*(S+1)+3)) _ ?_ ?_
    · intro hf r' hg
      have eq := (compareTerminal_eq _ _ _).mp hf
      simpa only [eq,true_and] using second_runs S values target reference r' env hg value
    · intro hf r' hg
      have neq : values 0≠target 0 := fun eq => hf ((compareTerminal_eq _ _ _).mpr eq)
      simpa only [neq,false_and,ite_false] using halt_runs S reference r' hg (26*(S+1)+(26*(S+1)+3)) (by omega)
  exact hr.mono (by omega)

end QuartetApprox.TreeWordProfileMatch
