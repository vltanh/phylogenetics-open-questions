module
public import QuartetApprox.MinCutWordTreeFetch
public import QuartetApprox.MinCutWordLeafEmit
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeLeaf
open WordProgram

def readSlots : Fin 3 → Fin 64 := ![41,49,51]
def emitSlots : Fin 2 → Fin 64 := ![49,48]
theorem readSlots_injective : Function.Injective readSlots := by decide
theorem emitSlots_injective : Function.Injective emitSlots := by decide
def readProgram := StackRead.program readSlots
def emitProgram := LeafEmit.program emitSlots
def program := sequence readProgram emitProgram

set_option maxHeartbeats 3000000 in
theorem runs_program (parent : Problem) (tail : List Problem) (acc : List Bool) (x : Nat)
    (singleton : parent.vertices=[x]) (r : RegisterFile 63) (S : Nat) (size : WordBound S r)
    (vertices : r 41=Capacity.verticesWord parent.vertices) (code : DepthFirst.Code 50 48 tail acc r)
    (reserve : acc.length+Forest.codeSize (parent::tail)≤S) :
    program.Runs (30*(S+1)) r (fun out =>
      DepthFirst.Code 50 48 tail ((outputCode (.tip x)).reverse++acc) out ∧ WordBound S out) := by
  have source : r (readSlots 0)=encodeWord (List.replicate x true)++[] := by
    simpa only [show readSlots 0=(41 : Fin 64) by decide,Capacity.verticesWord,singleton,List.map_cons,List.map_nil,
      encodeWords_cons,encodeWords_nil] using vertices
  obtain ⟨first,he1,empty,label,work,firstBound,frame⟩ := StackRead.runs_program readSlots readSlots_injective
    (List.replicate x true) [] r S size source
  have prefixWord : first.registers (emitSlots 1)=acc := (frame 48 (by decide)).trans code.2
  have space : (outputCode (.tip x)).length+acc.length≤S := by
    have cost : parent.codeSize=x+2 := by
      simp only [Problem.codeSize,singleton,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
      omega
    simp only [Forest.codeSize,List.map_cons,List.sum_cons] at reserve
    rw [cost] at reserve
    simp only [outputCode,List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega
  have labelInput : first.registers (emitSlots 0)=List.replicate x true := label
  obtain ⟨last,he2,consumed,result,lastBound,emitFrame⟩ := LeafEmit.runs_program emitSlots emitSlots_injective
    x acc first.registers S firstBound labelInput prefixWord space
  have agenda : last.registers 50=Forest.wire tail := (emitFrame 50 (by decide)).trans ((frame 50 (by decide)).trans code.1)
  have output : last.registers 48=(outputCode (.tip x)).reverse++acc := result
  have whole := sequence_eval readProgram emitProgram _ _ _ _ _ he1 he2
  have run : program.Runs (15*(S+1)+10*(S+1)+1) r (fun out =>
      DepthFirst.Code 50 48 tail ((outputCode (.tip x)).reverse++acc) out ∧ WordBound S out) := by
    refine ⟨last.mapState .second,?_,⟨agenda,output⟩,lastBound⟩
    simpa only [program,readProgram,emitProgram,WordProgram.sequence,WordConfig.mapState] using whole
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.TreeLeaf
