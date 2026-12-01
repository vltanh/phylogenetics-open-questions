module
public import QuartetApprox.MinCutWordMaxFlowCode
public import QuartetApprox.MinCutWordMaxFlowMath
public import QuartetApprox.MinCutWordInitializeMatrix
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

def zeroSlots : Fin 9 → Fin 32 := ![17,5,1,3,4,6,7,8,9]
theorem zeroSlots_injective : Function.Injective zeroSlots := by decide
def fuelSlots : Fin 3 → Fin 32 := ![5,27,16]
theorem fuelSlots_injective : Function.Injective fuelSlots := by decide
def zeroMatrix := InitializeMatrix.program.mapRegisters zeroSlots
def clearFlags := sequence (clearProgram (25 : Fin 32))
  (sequence (clearProgram (26 : Fin 32)) (clearProgram (14 : Fin 32)))
def fuelCopy := copyProgram fuelSlots
def fuelPush := WordPush.program (27 : Fin 32) true
def startProgram := sequence zeroMatrix (sequence clearFlags (sequence fuelCopy fuelPush))
def startWrites : Finset (Fin 32) := {1,3,4,6,7,8,9,14,16,25,26,27}
def flagsCleared (r : RegisterFile 31) :=
  Function.update (Function.update (Function.update r (25 : Fin 32) []) (26 : Fin 32) []) (14 : Fin 32) []

theorem runs_clearFlags (r : RegisterFile 31) (S : Nat) (size : WordBound S r) :
    clearFlags.Runs (10*(S+1)) r (fun out => out=flagsCleared r) := by
  let first := Function.update r (25 : Fin 32) []
  let second := Function.update first (26 : Fin 32) []
  have h1 := eval_clearProgram (25 : Fin 32) r
  have h2 := eval_clearProgram (26 : Fin 32) first
  have h3 := eval_clearProgram (14 : Fin 32) second
  have h23 := sequence_eval (clearProgram (26 : Fin 32)) (clearProgram (14 : Fin 32)) _ _ _ _ _ h2 h3
  have hall := sequence_eval (clearProgram (25 : Fin 32))
    (sequence (clearProgram (26 : Fin 32)) (clearProgram (14 : Fin 32))) _ _ _ _ _ h1 h23
  have run : clearFlags.Runs ((r 25).length+2+((first 26).length+2+((second 14).length+2)+1)+1) r
      (fun out => out=flagsCleared r) := by
    refine ⟨⟨.second (.second true),flagsCleared r⟩,?_,rfl⟩
    simpa only [clearFlags,WordProgram.sequence,WordConfig.mapState,flagsCleared,first,second,clearProgram] using hall
  apply run.mono
  have h25 := size 25
  have h26 := size 26
  have h14 := size 14
  simp only [first,second,Function.update_of_ne (show (26 : Fin 32)≠25 by decide),
    Function.update_of_ne (show (14 : Fin 32)≠26 by decide),
    Function.update_of_ne (show (14 : Fin 32)≠25 by decide)]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_start {n : Nat} (W S : Nat) (r : RegisterFile 31) (size : WordBound S r)
    (big : storageBound n W≤S) (hn : r 17=List.replicate n true) (hW : r 5=List.replicate W true) :
    startProgram.Runs (150*(S+1)^2) r (fun out => StreamFrame startWrites out r ∧ WordBound S out ∧
      Code W (Flow.zeroRuntime (Fin n)) out ∧ out 27=List.replicate (W+1) true) := by
  obtain ⟨first,he1,hp⟩ := InitializeMatrix.program_runs_saved zeroSlots zeroSlots_injective
    n W S big r (fun i => size _) (by simpa [zeroSlots] using hn) (by simpa [zeroSlots] using hW)
  have firstBound : WordBound S first.registers := InitializeRepeat.framed_bound zeroSlots
    r first.registers S size hp.2.2.2.1 hp.2.2.2.2
  have firstFrame : StreamFrame startWrites first.registers r := by
    intro j hj
    have outside : ∀ j : Fin 32,j∉startWrites → j=17 ∨ j=5 ∨ (¬∃ i,zeroSlots i=j) := by decide
    rcases outside j hj with rfl | rfl | hout
    · simpa [zeroSlots] using hp.1
    · simpa [zeroSlots] using hp.2.1
    · exact hp.2.2.2.2 j hout
  obtain ⟨cleared,he2,hclear⟩ := runs_clearFlags first.registers S firstBound
  have clearedBound : WordBound S cleared.registers := by
    rw [hclear]
    exact ((firstBound.update S first.registers 25 [] (by simp)).update S _ 26 [] (by simp)).update S _ 14 [] (by simp)
  have clearedFrame : StreamFrame startWrites cleared.registers first.registers := by
    rw [hclear]
    intro j hj
    have outside : ∀ j : Fin 32,j∉startWrites → j≠14 ∧ j≠26 ∧ j≠25 := by decide
    have hout := outside j hj
    simp only [flagsCleared,Function.update_of_ne hout.1,Function.update_of_ne hout.2.1,Function.update_of_ne hout.2.2]
  have clearedW : cleared.registers 5=List.replicate W true :=
    (clearedFrame 5 (by decide)).trans ((firstFrame 5 (by decide)).trans hW)
  let copied := copyRegisters fuelSlots cleared.registers
  have he3 := copyProgram_eval fuelSlots fuelSlots_injective cleared.registers
  have copiedBound : WordBound S copied := AugmentMatrix.copy_bound fuelSlots cleared.registers S clearedBound
  have copiedFuel : copied 27=List.replicate W true := by
    simpa only [copied,show fuelSlots 1=(27 : Fin 32) by decide,show fuelSlots 0=(5 : Fin 32) by decide] using
      (copyRegisters_target fuelSlots cleared.registers).trans clearedW
  have copiedFrame : StreamFrame startWrites copied cleared.registers := by
    intro j hj
    have outside : ∀ j : Fin 32,j∉startWrites → j≠fuelSlots 1 ∧ j≠fuelSlots 2 := by decide
    have hout := outside j hj
    exact copyRegisters_frame fuelSlots cleared.registers j hout.1 hout.2
  let out := Function.update copied (27 : Fin 32) (true::copied 27)
  have he4 := WordPush.eval_push (27 : Fin 32) true copied
  have h34 := sequence_eval fuelCopy fuelPush _ _ _ _ _ he3 he4
  have h234 := sequence_eval clearFlags (sequence fuelCopy fuelPush) _ _ _ _ _ he2 h34
  have hall := sequence_eval zeroMatrix (sequence clearFlags (sequence fuelCopy fuelPush)) _ _ _ _ _ he1 h234
  have budget : W+1≤S := by
    have hw : W+1≤ storageBound n W := by unfold storageBound; omega
    exact hw.trans big
  have outBound : WordBound S out := copiedBound.update S copied 27 (true::copied 27)
    (by simpa only [copiedFuel,List.length_cons,List.length_replicate] using budget)
  have copiedFixed : ∀ j : Fin 32,j∈({1,14,25,26} : Finset (Fin 32)) → copied j=cleared.registers j := by
    intro j hj
    have outside : ∀ j : Fin 32,j∈({1,14,25,26} : Finset (Fin 32)) → j≠fuelSlots 1 ∧ j≠fuelSlots 2 := by decide
    have hout := outside j hj
    exact copyRegisters_frame fuelSlots cleared.registers j hout.1 hout.2
  have run : startProgram.Runs
      (100*(S+1)^2+(10*(S+1)+((cleared.registers (fuelSlots 1)).length+
        (cleared.registers (fuelSlots 2)).length+7*(cleared.registers (fuelSlots 0)).length+10+2+1)+1)+1) r
      (fun out => StreamFrame startWrites out r ∧ WordBound S out ∧
        Code W (Flow.zeroRuntime (Fin n)) out ∧ out 27=List.replicate (W+1) true) := by
    refine ⟨⟨.second (.second (.second true)),out⟩,?_,?_,outBound,?_,?_⟩
    · simpa only [startProgram,zeroMatrix,fuelCopy,fuelPush,WordProgram.sequence,WordConfig.mapState,out] using hall
    · intro j hj
      have hout : j≠27 := by intro h; subst j; exact hj (by decide)
      exact (Function.update_of_ne hout _ _).trans
        ((copiedFrame j hj).trans ((clearedFrame j hj).trans (firstFrame j hj)))
    · refine ⟨?_,?_,?_,?_⟩
      · have matrix : cleared.registers 1=flowArray W (fun _ _ : Fin n => 0) := by
          rw [hclear]
          simpa only [flagsCleared,Function.update_of_ne (show (1 : Fin 32)≠14 by decide),
            Function.update_of_ne (show (1 : Fin 32)≠26 by decide),
            Function.update_of_ne (show (1 : Fin 32)≠25 by decide),show zeroSlots 2=(1 : Fin 32) by decide] using hp.2.2.1
        simpa only [out,Function.update_of_ne (show (1 : Fin 32)≠27 by decide),Flow.zeroRuntime] using
          (copiedFixed 1 (by decide)).trans matrix
      · simp only [out,Function.update_of_ne (show (25 : Fin 32)≠27 by decide),copiedFixed 25 (by decide),hclear,
          flagsCleared,Function.update_of_ne (show (25 : Fin 32)≠14 by decide),
          Function.update_of_ne (show (25 : Fin 32)≠26 by decide),Function.update_self,Flow.zeroRuntime,List.replicate_zero]
      · simp only [out,Function.update_of_ne (show (14 : Fin 32)≠27 by decide),copiedFixed 14 (by decide),hclear,
          flagsCleared,Function.update_self]
      · simp only [out,Function.update_of_ne (show (26 : Fin 32)≠27 by decide),copiedFixed 26 (by decide),hclear,
          flagsCleared,Function.update_of_ne (show (26 : Fin 32)≠14 by decide),Function.update_self,Flow.zeroRuntime]
    · simp only [out,Function.update_self,copiedFuel,List.replicate_succ]
  apply run.mono
  have a := clearedBound (fuelSlots 1)
  have b := clearedBound (fuelSlots 2)
  have c := clearedBound (fuelSlots 0)
  nlinarith

end QuartetApprox.MinCut.Word.MaxFlow
