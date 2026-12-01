module
public import QuartetApprox.TreeWordProfileBody
@[expose] public section
namespace QuartetApprox.TreeWordProfileGuard
open WordProgram TreeWordScoreGuard
open TreeWordTripleData (StrictTriple)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def inner := compareGuard (comparisonSlots 2 3) .lt TreeWordProfileBody.program (haltProgram 31)
def program := compareGuard (comparisonSlots 1 2) .lt inner (haltProgram 31)
def wantedAcc (values target : Fin 3 → Nat) (value : Fin 3) (acc : List Bool) :=
  (TreeWordProfileData.emission (target 0) (target 1) (target 2)
    (values 0) (values 1) (values 2) value).reverse++acc

theorem inner_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : TreeWordProfileMatch.Environment S values target reference) (h : Good S reference r)
    (value : Fin 3) (tail : List Bool)
    (source : values 1<values 2 → reference 18=tagBits value++tail) :
    inner.Runs (136*(S+1)) r
      (Result S reference (if values 1<values 2 then tail else reference 18)
        (if values 1<values 2 then wantedAcc values target value (reference 20) else reference 20)) := by
  have hr : inner.Runs (26*(S+1)+110*(S+1)) r
      (Result S reference (if values 1<values 2 then tail else reference 18)
        (if values 1<values 2 then wantedAcc values target value (reference 20) else reference 20)) := by
    refine guard_runs S (values 1) (values 2) 2 3 (by decide) reference r h
      (TreeWordProfileMatch.current_code S values target reference r env h 1)
      (TreeWordProfileMatch.current_code S values target reference r env h 2)
      (env.currentBound 1) (env.currentBound 2) .lt _ _ (110*(S+1)) _ ?_ ?_
    · intro hf r' hg
      have hl := (compareTerminal_lt _ _ _).mp hf
      simpa only [hl,ite_true,wantedAcc] using
        TreeWordProfileBody.body_runs S values target reference r' env hg value tail (source hl)
    · intro hf r' hg
      have hl : ¬values 1<values 2 := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
      simpa only [hl,ite_false] using halt_runs S reference r' hg (110*(S+1)) (by omega)
  exact hr.mono (by omega)

theorem triple_runs (S : Nat) (values target : Fin 3 → Nat) (reference r : Registers)
    (env : TreeWordProfileMatch.Environment S values target reference) (h : Good S reference r)
    (value : Fin 3) (tail : List Bool)
    (source : StrictTriple (values 0) (values 1) (values 2) → reference 18=tagBits value++tail) :
    program.Runs (200*(S+1)) r
      (Result S reference (if StrictTriple (values 0) (values 1) (values 2) then tail else reference 18)
        (if StrictTriple (values 0) (values 1) (values 2) then
          wantedAcc values target value (reference 20) else reference 20)) := by
  have hr : program.Runs (26*(S+1)+136*(S+1)) r
      (Result S reference (if StrictTriple (values 0) (values 1) (values 2) then tail else reference 18)
        (if StrictTriple (values 0) (values 1) (values 2) then
          wantedAcc values target value (reference 20) else reference 20)) := by
    refine guard_runs S (values 0) (values 1) 1 2 (by decide) reference r h
      (TreeWordProfileMatch.current_code S values target reference r env h 0)
      (TreeWordProfileMatch.current_code S values target reference r env h 1)
      (env.currentBound 0) (env.currentBound 1) .lt _ _ (136*(S+1)) _ ?_ ?_
    · intro hf r' hg
      have hl := (compareTerminal_lt _ _ _).mp hf
      have hi := inner_runs S values target reference r' env hg value tail (fun last => source ⟨hl,last⟩)
      simpa only [StrictTriple,hl,true_and,inner] using hi
    · intro hf r' hg
      have hl : ¬values 0<values 1 := fun hl => hf ((compareTerminal_lt _ _ _).mpr hl)
      simpa only [StrictTriple,hl,false_and,ite_false] using halt_runs S reference r' hg (136*(S+1)) (by omega)
  exact hr.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordProfileGuard
