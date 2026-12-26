module
public import QuartetApprox.TreeWordInstallPlug
public import QuartetApprox.TreeWordConstant
@[expose] public section
namespace QuartetApprox.TreeWordInstall.BuildLeaf
open WordProgram MinCut.Word

def moveSlots : Fin 2 → Fin 16 := ![3,4]
theorem moveSlots_injective : Function.Injective moveSlots := by decide
def program := sequence (clearProgram (4 : Fin 16))
  (sequence (TreeWordConstant.program [false] (4 : Fin 16))
    (sequence (addProgram moveSlots) (TreeWordConstant.program [true] (4 : Fin 16))))

theorem runs_program (y : Nat) (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file 3=List.replicate y true) (space : (outputCode (.tip y)).length≤S) :
    program.Runs (15*(S+1)) file (fun out => out 4=outputCode (.tip y) ∧ out 3=[] ∧
      WordBound S out ∧ ∀ j,j≠3 → j≠4 → out j=file j) := by
  let cleared := Function.update file (4 : Fin 16) []
  let first := Function.update cleared (4 : Fin 16) [false]
  let moved := moveRegisters moveSlots (List.replicate y true) [false] first
  let out := Function.update moved (4 : Fin 16) (true::moved 4)
  have he1 := eval_clearProgram (4 : Fin 16) file
  have he2 := TreeWordConstant.eval_prepend [false] (4 : Fin 16) cleared
  simp only [cleared,Function.update_self,List.append_nil] at he2
  have source : first (moveSlots 0)=List.replicate y true := by simpa [first,cleared,moveSlots] using input
  have dest : first (moveSlots 1)=[false] := by simp [first,moveSlots]
  have he3 := eval_move moveSlots moveSlots_injective (List.replicate y true) [false] first source dest
  have he4 := TreeWordConstant.eval_prepend [true] (4 : Fin 16) moved
  have h34 := sequence_eval (addProgram moveSlots) (TreeWordConstant.program [true] (4 : Fin 16)) _ _ _ _ _ he3 he4
  have h234 := sequence_eval (TreeWordConstant.program [false] (4 : Fin 16))
    (sequence (addProgram moveSlots) (TreeWordConstant.program [true] (4 : Fin 16))) _ _ _ _ _ he2 h34
  have whole := sequence_eval (clearProgram (4 : Fin 16)) _ _ _ _ _ _ he1 h234
  have value : out 4=outputCode (.tip y) := by
    simp [out,moved,moveRegisters,moveSlots,outputCode,List.reverse_replicate]
  have empty : out 3=[] := by simp [out,moved,moveRegisters,moveSlots]
  have frame : ∀ j,j≠3 → j≠4 → out j=file j := by
    intro j h3 h4
    simp only [out,moved,moveRegisters,moveSlots,first,cleared,Matrix.cons_val,
      Function.update_of_ne h3,Function.update_of_ne h4]
  have bound : WordBound S out := by
    intro j
    by_cases h3 : j=3
    · subst j; rw [empty]; simp
    by_cases h4 : j=4
    · subst j; rw [value]; exact space
    rw [frame j h3 h4]
    exact size j
  have run : program.Runs ((file 4).length+2+(2+(2*y+2+2+1)+1)+1) file
      (fun out => out 4=outputCode (.tip y) ∧ out 3=[] ∧ WordBound S out ∧ ∀ j,j≠3 → j≠4 → out j=file j) := by
    refine ⟨⟨.second (.second (.second 0)),out⟩,?_,value,empty,bound,frame⟩
    simpa only [program,clearProgram,WordProgram.sequence,WordConfig.mapState,List.length_replicate,
      List.length_cons,List.length_nil,List.cons_append,List.nil_append,Nat.reduceAdd,out,first] using whole
  have hy : y≤S := by simpa only [input,List.length_replicate] using size 3
  have old := size 4
  exact run.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordInstall.BuildLeaf
