module
public import QuartetApprox.TreeWordInstallCoreRun
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Plug
open WordProgram
open MinCut.Word

def moveSlots : Fin 2 → Fin 5 := ![2,0]
theorem moveSlots_injective : Function.Injective moveSlots := by decide
def finishProgram := addProgram moveSlots
def program := sequence (clearProgram (2 : Fin 5)) (sequence Core.program finishProgram)

set_option maxHeartbeats 3000000 in
theorem runs_program (below t : Tree Nat) (file : RegisterFile 4) (S : Nat) (size : WordBound S file)
    (input : file 0=outputCode t) (lower : file 1=outputCode below)
    (space : (outputCode (plug below t)).length≤S) :
    program.Runs (35*(S+1)^2) file (fun out => out 0=outputCode (plug below t) ∧ out 1=outputCode below ∧ WordBound S out) := by
  let cleared := Function.update file (2 : Fin 5) []
  have he1 := eval_clearProgram (2 : Fin 5) file
  have clearBound := size.update S file 2 [] (by simp)
  have clearInput : cleared 0=outputCode t := by simpa [cleared] using input
  have clearLower : cleared 1=outputCode below := by simpa [cleared] using lower
  obtain ⟨middle,he2,hp⟩ := Core.runs_program below t [] cleared S clearBound clearInput clearLower
    (Function.update_self _ _ _) (by simpa only [List.length_nil,Nat.add_zero] using space)
  have reversed : middle.registers (moveSlots 0)=(outputCode (plug below t)).reverse := by
    simpa only [moveSlots,Matrix.cons_val,List.append_nil] using hp.2.2.1
  have empty : middle.registers (moveSlots 1)=[] := hp.1
  let out := moveRegisters moveSlots (outputCode (plug below t)).reverse [] middle.registers
  have he3 := eval_move moveSlots moveSlots_injective (outputCode (plug below t)).reverse [] middle.registers reversed empty
  have h23 := sequence_eval Core.program finishProgram _ _ _ _ _ he2 he3
  have whole := sequence_eval (clearProgram (2 : Fin 5)) (sequence Core.program finishProgram) _ _ _ _ _ he1 h23
  have outBound : WordBound S out := by
    dsimp only [out,moveRegisters]
    exact (hp.2.2.2.update S middle.registers (moveSlots 0) [] (by simp)).update S _ (moveSlots 1) _
      (by simpa only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] using space)
  have output : out 0=outputCode (plug below t) := by simp [out,moveRegisters,moveSlots]
  have saved : out 1=outputCode below := by
    simpa only [out,moveRegisters,moveSlots,Matrix.cons_val,
      Function.update_of_ne (show (1 : Fin 5)≠0 by decide),Function.update_of_ne (show (1 : Fin 5)≠2 by decide)] using hp.2.1
  have run : program.Runs ((file 2).length+2+(25*(S+1)^2+(2*((outputCode (plug below t)).reverse).length+2)+1)+1) file
      (fun out => out 0=outputCode (plug below t) ∧ out 1=outputCode below ∧ WordBound S out) := by
    refine ⟨⟨.second (.second .halt),out⟩,?_,output,saved,outBound⟩
    simpa only [program,clearProgram,finishProgram,WordProgram.sequence,WordConfig.mapState,out] using whole
  have old := size 2
  exact run.mono (by simp only [List.length_reverse]; nlinarith)

theorem runs_saved {K : Nat} (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (below t : Tree Nat) (file : RegisterFile K) (S : Nat) (size : WordBound S file)
    (input : file (slot 0)=outputCode t) (lower : file (slot 1)=outputCode below)
    (space : (outputCode (plug below t)).length≤S) :
    (program.mapRegisters slot).Runs (35*(S+1)^2) file (fun out => out (slot 0)=outputCode (plug below t) ∧
      out (slot 1)=outputCode below ∧ WordBound S out ∧ ∀ j,(¬∃ i,slot i=j) → out j=file j) := by
  let localFile : RegisterFile 4 := fun i => file (slot i)
  obtain ⟨last,exec,h0,h1,bound⟩ := runs_program below t localFile S (fun i => size _) input lower space
  have hm := eval_mapRegisters program slot hi file (35*(S+1)^2) ⟨program.start,localFile⟩
  rw [exec,Option.map_some] at hm
  have hin : Function.extend slot localFile file=file := extend_registerFile_self slot hi file
  refine ⟨last.mapRegisters slot file,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hin] using hm
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h0
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h1
  · intro j
    by_cases h : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := h
      simpa only [WordConfig.mapRegisters,hi.extend_apply] using bound i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ h] using size j
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordInstall.Plug
