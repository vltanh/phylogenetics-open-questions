module
public import QuartetApprox.TreeWordInstallBuildLeaf
@[expose] public section
namespace QuartetApprox.TreeWordInstall.BuildFork
open WordProgram MinCut.Word

def leftSlots : Fin 2 → Fin 16 := ![3,13]
def rightSlots : Fin 2 → Fin 16 := ![15,13]
def finishSlots : Fin 2 → Fin 16 := ![13,4]
theorem leftSlots_injective : Function.Injective leftSlots := by decide
theorem rightSlots_injective : Function.Injective rightSlots := by decide
theorem finishSlots_injective : Function.Injective finishSlots := by decide

def tailProgram := sequence (addProgram rightSlots)
  (sequence (clearProgram (4 : Fin 16)) (addProgram finishSlots))
def program := sequence (clearProgram (13 : Fin 16))
  (sequence (TreeWordConstant.program [false] (13 : Fin 16)) (sequence (addProgram leftSlots) tailProgram))

set_option maxHeartbeats 3000000 in
theorem runs_program (left right : List Bool) (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (leftInput : file 3=left) (rightInput : file 15=right) (space : (false::(left++right)).length≤S) :
    program.Runs (25*(S+1)) file (fun out => out 4=false::(left++right) ∧ out 3=[] ∧ out 15=[] ∧
      out 13=[] ∧ WordBound S out ∧ ∀ j,j≠3 → j≠4 → j≠13 → j≠15 → out j=file j) := by
  let r1 := Function.update file (13 : Fin 16) []
  let r2 := Function.update r1 (13 : Fin 16) [false]
  let r3 := moveRegisters leftSlots left [false] r2
  let r4 := moveRegisters rightSlots right (left.reverse++[false]) r3
  let r5 := Function.update r4 (4 : Fin 16) []
  let reversed := right.reverse++left.reverse++[false]
  let out := moveRegisters finishSlots reversed [] r5
  have he1 := eval_clearProgram (13 : Fin 16) file
  have he2 := TreeWordConstant.eval_prepend [false] (13 : Fin 16) r1
  simp only [r1,Function.update_self,List.append_nil] at he2
  have leftSource : r2 (leftSlots 0)=left := by simpa [r2,r1,leftSlots] using leftInput
  have leftDest : r2 (leftSlots 1)=[false] := by simp [r2,leftSlots]
  have he3 := eval_move leftSlots leftSlots_injective left [false] r2 leftSource leftDest
  have rightSource : r3 (rightSlots 0)=right := by simpa [r3,moveRegisters,leftSlots,rightSlots,r2,r1] using rightInput
  have rightDest : r3 (rightSlots 1)=left.reverse++[false] := by simp [r3,moveRegisters,leftSlots,rightSlots]
  have he4 := eval_move rightSlots rightSlots_injective right (left.reverse++[false]) r3 rightSource rightDest
  have he5 := eval_clearProgram (4 : Fin 16) r4
  have finishSource : r5 (finishSlots 0)=reversed := by simp [r5,r4,moveRegisters,rightSlots,finishSlots,reversed,List.append_assoc]
  have finishDest : r5 (finishSlots 1)=[] := by simp [r5,finishSlots]
  have he6 := eval_move finishSlots finishSlots_injective reversed [] r5 finishSource finishDest
  have h56 := sequence_eval (clearProgram (4 : Fin 16)) (addProgram finishSlots) _ _ _ _ _ he5 he6
  have h456 := sequence_eval (addProgram rightSlots) (sequence (clearProgram (4 : Fin 16)) (addProgram finishSlots)) _ _ _ _ _ he4 h56
  have h3456 := sequence_eval (addProgram leftSlots) tailProgram _ _ _ _ _ he3 h456
  have h23456 := sequence_eval (TreeWordConstant.program [false] (13 : Fin 16)) (sequence (addProgram leftSlots) tailProgram) _ _ _ _ _ he2 h3456
  have whole := sequence_eval (clearProgram (13 : Fin 16)) _ _ _ _ _ _ he1 h23456
  have result : out 4=false::(left++right) := by
    simp [out,moveRegisters,finishSlots,reversed,List.reverse_append,List.reverse_cons,List.append_assoc]
  have empty3 : out 3=[] := by simp [out,moveRegisters,finishSlots,r5,r4,rightSlots,r3,leftSlots]
  have empty15 : out 15=[] := by simp [out,moveRegisters,finishSlots,r5,r4,rightSlots]
  have empty13 : out 13=[] := by simp [out,moveRegisters,finishSlots]
  have frame : ∀ j,j≠3 → j≠4 → j≠13 → j≠15 → out j=file j := by
    intro j h3 h4 h13 h15
    simp only [out,moveRegisters,finishSlots,r5,r4,rightSlots,r3,leftSlots,r2,r1,Matrix.cons_val,
      Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h13,Function.update_of_ne h15]
  have bound : WordBound S out := by
    intro j
    by_cases h3 : j=3
    · subst j; rw [empty3]; simp
    by_cases h4 : j=4
    · subst j; rw [result]; exact space
    by_cases h13 : j=13
    · subst j; rw [empty13]; simp
    by_cases h15 : j=15
    · subst j; rw [empty15]; simp
    rw [frame j h3 h4 h13 h15]
    exact size j
  have old4 : (r4 4).length=(file 4).length := by simp [r4,moveRegisters,rightSlots,r3,leftSlots,r2,r1]
  have run : program.Runs ((file 13).length+2+(2+(2*left.length+2+
      (2*right.length+2+((file 4).length+2+(2*reversed.length+2)+1)+1)+1)+1)+1) file
      (fun out => out 4=false::(left++right) ∧ out 3=[] ∧ out 15=[] ∧ out 13=[] ∧ WordBound S out ∧
        ∀ j,j≠3 → j≠4 → j≠13 → j≠15 → out j=file j) := by
    refine ⟨⟨.second (.second (.second (.second (.second .halt)))),out⟩,?_,result,empty3,empty15,empty13,bound,frame⟩
    simpa only [program,tailProgram,clearProgram,WordProgram.sequence,WordConfig.mapState,old4,
      List.length_cons,List.length_nil,Nat.reduceAdd,out,r2] using whole
  have old13 := size 13
  have old := size 4
  apply run.mono
  simp only [reversed,List.length_append,List.length_reverse,List.length_cons,List.length_nil] at space ⊢
  omega

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordInstall.BuildFork
