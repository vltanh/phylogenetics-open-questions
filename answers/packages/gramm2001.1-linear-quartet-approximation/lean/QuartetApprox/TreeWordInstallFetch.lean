module
public import QuartetApprox.TreeWordInstallPlug
public import QuartetApprox.TreeWordConstant
public import QuartetApprox.MinCutWordArray
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Fetch
open WordProgram MinCut.Word

def source (which : Fin 2) : Fin 16 := if which=0 then 1 else 2
def slots (which : Fin 2) : Fin 6 → Fin 16 := ![source which,8,9,3,10,11]
theorem slots_injective (which : Fin 2) : Function.Injective (slots which) := by
  fin_cases which <;> decide

def program (which : Fin 2) (index : Nat) := sequence (clearProgram (8 : Fin 16))
  (sequence (TreeWordConstant.program (List.replicate index true) (8 : Fin 16)) (arrayProgram (slots which)))

def writes : Finset (Fin 16) := {3,8,9,10,11}

set_option maxHeartbeats 3000000 in
theorem runs_program (which : Fin 2) (before after : List (List Bool)) (word : List Bool)
    (file : RegisterFile 15) (S : Nat) (size : WordBound S file)
    (input : file (source which)=encodeWords (before++word::after)) (indexBound : before.length≤S) :
    (program which before.length).Runs (45*(S+1)) file (fun out => out 3=word ∧ WordBound S out ∧
      ∀ j,j∉writes → out j=file j) := by
  let cleared := Function.update file (8 : Fin 16) []
  let indexed := Function.update cleared (8 : Fin 16) (List.replicate before.length true)
  let out := arrayRegisters (slots which) after word indexed
  have he1 := eval_clearProgram (8 : Fin 16) file
  have he2 := TreeWordConstant.eval_prepend (List.replicate before.length true) (8 : Fin 16) cleared
  simp only [cleared,Function.update_self,List.append_nil] at he2
  have b1 := size.update S file 8 [] (by simp)
  have b2 := b1.update S cleared 8 (List.replicate before.length true) (by simpa using indexBound)
  have savedInput : indexed (slots which 0)=encodeWords (before++word::after) := by
    fin_cases which <;> simpa [indexed,cleared,slots,source] using input
  have savedIndex : indexed (slots which 1)=List.replicate before.length true := by simp [indexed,slots]
  have he3 := eval_array_linear (slots which) (slots_injective which) before after word indexed S b2 savedInput savedIndex
  have h23 := sequence_eval (TreeWordConstant.program (List.replicate before.length true) (8 : Fin 16))
    (arrayProgram (slots which)) _ _ _ _ _ he2 he3
  have whole := sequence_eval (clearProgram (8 : Fin 16))
    (sequence (TreeWordConstant.program (List.replicate before.length true) (8 : Fin 16)) (arrayProgram (slots which)))
    _ _ _ _ _ he1 h23
  have value : out 3=word := array_value (slots which) (slots_injective which) after word indexed
  have bound : WordBound S out := arrayRegisters_size (slots which) (slots_injective which) before after word indexed S b2 savedInput
  have frame : ∀ j,j∉writes → out j=file j := by
    intro j hj
    have ne3 : j≠3 := by intro h; subst j; simp [writes] at hj
    have ne8 : j≠8 := by intro h; subst j; simp [writes] at hj
    have ne9 : j≠9 := by intro h; subst j; simp [writes] at hj
    have ne10 : j≠10 := by intro h; subst j; simp [writes] at hj
    have ne11 : j≠11 := by intro h; subst j; simp [writes] at hj
    have hf := array_frame (slots which) (slots_injective which) after word indexed j
      (by simpa only [slots,Matrix.cons_val] using ne9)
      (by simpa only [slots,Matrix.cons_val] using ne3)
      (by simpa only [slots,Matrix.cons_val] using ne10)
      (by simpa only [slots,Matrix.cons_val] using ne11)
    simpa only [indexed,cleared,Function.update_of_ne ne8] using hf
  have run : (program which before.length).Runs ((file 8).length+2+(before.length+1+33*(S+1)+1)+1) file
      (fun out => out 3=word ∧ WordBound S out ∧ ∀ j,j∉writes → out j=file j) := by
    refine ⟨⟨.second (.second (.second .halt)),out⟩,?_,value,bound,frame⟩
    simpa only [program,clearProgram,WordProgram.sequence,WordConfig.mapState,List.length_replicate,out,indexed] using whole
  have old := size 8
  exact run.mono (by omega)

theorem program_finite (which : Fin 2) (index : Nat) : Finite (Control (program which index)) := by infer_instance

end QuartetApprox.TreeWordInstall.Fetch
