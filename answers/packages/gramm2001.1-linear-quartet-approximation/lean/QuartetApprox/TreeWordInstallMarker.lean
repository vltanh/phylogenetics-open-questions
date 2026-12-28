module
public import QuartetApprox.TreeWordInstallData
public import QuartetApprox.MinCutWordAugmentMatrix
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Marker
open WordProgram
open MinCut.Word

def copySlots : Fin 3 → Fin 5 := ![1,3,4]
def moveSlots : Fin 2 → Fin 5 := ![3,2]
theorem copySlots_injective : Function.Injective copySlots := by decide
theorem moveSlots_injective : Function.Injective moveSlots := by decide
def copied := copyProgram copySlots
def moved := addProgram moveSlots
def program := sequence copied moved

theorem runs_program (word acc : List Bool) (r : RegisterFile 4) (S : Nat) (size : WordBound S r)
    (below : r 1=word) (output : r 2=acc) (space : word.length+acc.length≤S) :
    program.Runs (15*(S+1)) r (fun out => out 0=r 0 ∧ out 1=word ∧ out 2=word.reverse++acc ∧
      out 3=[] ∧ out 4=[] ∧ WordBound S out) := by
  let first := copyRegisters copySlots r
  have he1 := copyProgram_eval copySlots copySlots_injective r
  have source : first (moveSlots 0)=word := by
    simpa only [first,copySlots,moveSlots,Matrix.cons_val] using (copyRegisters_target copySlots r).trans below
  have accumulator : first (moveSlots 1)=acc := by
    simpa only [first,copySlots,moveSlots,copyRegisters,Matrix.cons_val,
      Function.update_of_ne (show (2 : Fin 5)≠3 by decide),Function.update_of_ne (show (2 : Fin 5)≠4 by decide)] using output
  let out := moveRegisters moveSlots word acc first
  have he2 := eval_move moveSlots moveSlots_injective word acc first source accumulator
  have whole := sequence_eval copied moved _ _ _ _ _ he1 he2
  have firstBound := AugmentMatrix.copy_bound copySlots r S size
  have outBound : WordBound S out := by
    dsimp only [out,moveRegisters]
    exact (firstBound.update S first (moveSlots 0) [] (by simp)).update S _ (moveSlots 1) _
      (by simpa only [List.length_append,List.length_reverse] using space)
  have run : program.Runs ((r (copySlots 1)).length+(r (copySlots 2)).length+7*(r (copySlots 0)).length+10+
      (2*word.length+2)+1) r (fun out => out 0=r 0 ∧ out 1=word ∧ out 2=word.reverse++acc ∧
        out 3=[] ∧ out 4=[] ∧ WordBound S out) := by
    refine ⟨⟨.second .halt,out⟩,?_,?_,?_,?_,?_,?_,outBound⟩
    · simpa only [program,copied,moved,WordProgram.sequence,WordConfig.mapState,out,first] using whole
    · simp [out,moveRegisters,moveSlots,first,copyRegisters,copySlots,Function.update]
    · simpa only [out,moveRegisters,moveSlots,first,copyRegisters,copySlots,Matrix.cons_val,
        Function.update_of_ne (show (1 : Fin 5)≠2 by decide),Function.update_of_ne (show (1 : Fin 5)≠3 by decide),
        Function.update_of_ne (show (1 : Fin 5)≠4 by decide)] using below
    · simp [out,moveRegisters,moveSlots]
    · simp [out,moveRegisters,moveSlots]
    · simp [out,moveRegisters,moveSlots,first,copyRegisters,copySlots,Function.update]
  have h3 := size (copySlots 1)
  have h4 := size (copySlots 2)
  have h1 := size (copySlots 0)
  have wordSize : word.length≤S := by simpa only [below] using size 1
  have sourceSize : (r (copySlots 0)).length≤S := h1
  exact run.mono (by omega)

end QuartetApprox.TreeWordInstall.Marker
