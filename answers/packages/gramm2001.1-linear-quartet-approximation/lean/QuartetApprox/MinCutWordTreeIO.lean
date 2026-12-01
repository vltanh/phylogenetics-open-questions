module
public import QuartetApprox.MinCutWordDepthFirst
public import QuartetApprox.MinCutWordWrite
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeIO
open WordProgram

def startMove : Fin 2 → Fin 64 := ![0,49]
def startWrite : Fin 2 → Fin 64 := ![49,50]
def finishMove : Fin 2 → Fin 64 := ![48,0]
theorem startMove_injective : Function.Injective startMove := by decide
theorem startWrite_injective : Function.Injective startWrite := by decide
theorem finishMove_injective : Function.Injective finishMove := by decide

def startProgram := sequence (addProgram startMove) (prependProgram startWrite)
def finishProgram := sequence (clearProgram (0 : Fin 64)) (addProgram finishMove)

theorem runs_start (parent : Problem) (r : RegisterFile 63) (S : Nat) (size : WordBound S r)
    (input : r 0=parent.wire) (empty49 : r 49=[]) (empty50 : r 50=[]) (empty48 : r 48=[])
    (space : (encodeWord parent.wire).length≤S) :
    startProgram.Runs (10*(S+1)) r (fun out => DepthFirst.Code 50 48 [parent] [] out ∧ WordBound S out) := by
  let moved := moveRegisters startMove parent.wire [] r
  have he1 := eval_move startMove startMove_injective parent.wire [] r input empty49
  have h49 : moved 49=parent.wire.reverse := by simp [moved,moveRegisters,startMove]
  have h50 : moved 50=[] := by simpa [moved,moveRegisters,startMove,Function.update] using empty50
  have he2 := eval_prepend startWrite startWrite_injective parent.wire [] moved h49 h50
  let out := prepended startWrite parent.wire [] moved
  have whole := sequence_eval (addProgram startMove) (prependProgram startWrite) _ _ _ _ _ he1 he2
  have inputSize : parent.wire.length≤S := by simpa only [input] using size 0
  have movedBound : WordBound S moved := by
    dsimp only [moved,moveRegisters]
    exact (size.update S r (startMove 0) [] (by simp)).update S _ (startMove 1) _
      (by simpa only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] using inputSize)
  have outBound : WordBound S out := by
    dsimp only [out,prepended]
    exact (movedBound.update S moved (startWrite 0) [] (by simp)).update S _ (startWrite 1) _
      (by simpa only [List.append_nil] using space)
  have agenda : out 50=Forest.wire [parent] := by
    simp [out,prepended,startWrite,Forest.wire]
  have accumulator : out 48=[] := by
    simpa [out,prepended,startWrite,moved,moveRegisters,startMove,Function.update] using empty48
  have run : startProgram.Runs (2*parent.wire.length+2+(3*parent.wire.length+3)+1) r
      (fun out => DepthFirst.Code 50 48 [parent] [] out ∧ WordBound S out) := by
    refine ⟨⟨.second .halt,out⟩,?_,⟨agenda,accumulator⟩,outBound⟩
    simpa only [startProgram,WordProgram.sequence,WordConfig.mapState,out,show (addProgram startMove).start=WordMoveState.read from rfl] using whole
  exact run.mono (by omega)

theorem runs_finish (word : List Bool) (r : RegisterFile 63) (S : Nat) (size : WordBound S r)
    (source : r 48=word.reverse) :
    finishProgram.Runs (10*(S+1)) r (fun out => out 0=word ∧ WordBound S out) := by
  let cleared := Function.update r (0 : Fin 64) []
  have he1 := eval_clearProgram (0 : Fin 64) r
  have h48 : cleared 48=word.reverse := by simpa [cleared] using source
  have he2 := eval_move finishMove finishMove_injective word.reverse [] cleared h48 (Function.update_self _ _ _)
  let out := moveRegisters finishMove word.reverse [] cleared
  have whole := sequence_eval (clearProgram (0 : Fin 64)) (addProgram finishMove) _ _ _ _ _ he1 he2
  have wordSize : word.length≤S := by simpa only [source,List.length_reverse] using size 48
  have clearedBound := size.update S r 0 [] (by simp)
  have outBound : WordBound S out := by
    dsimp only [out,moveRegisters]
    exact (clearedBound.update S cleared (finishMove 0) [] (by simp)).update S _ (finishMove 1) _
      (by simpa only [List.length_append,List.length_reverse,List.length_nil,Nat.add_zero] using wordSize)
  have output : out 0=word := by simp [out,moveRegisters,finishMove]
  have run : finishProgram.Runs ((r 0).length+2+(2*word.reverse.length+2)+1) r
      (fun out => out 0=word ∧ WordBound S out) := by
    refine ⟨⟨.second .halt,out⟩,?_,output,outBound⟩
    simpa only [finishProgram,clearProgram,WordProgram.sequence,WordConfig.mapState,out] using whole
  have old := size 0
  exact run.mono (by simp only [List.length_reverse]; omega)

end QuartetApprox.MinCut.Word.TreeIO
