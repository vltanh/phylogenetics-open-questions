module
public import QuartetApprox.MinCutWordDepthFirst
public import QuartetApprox.MinCutWordStackRead
public import QuartetApprox.MinCutWordLocalCutSaved
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeFetch
open WordProgram

def readSlots : Fin 3 → Fin 64 := ![50,40,49]
def parseSlots : Fin 8 → Fin 64 := ![40,41,42,43,44,45,46,47]
theorem readSlots_injective : Function.Injective readSlots := by decide
theorem parseSlots_injective : Function.Injective parseSlots := by decide
def readProgram := StackRead.program readSlots
def parseProgram := LocalParse.program.mapRegisters parseSlots
def program := sequence readProgram parseProgram

def Post (parent : Problem) (tail : List Problem) (acc : List Bool) (S : Nat) (out : RegisterFile 63) : Prop :=
  out 40=parent.wire ∧ out 41=Capacity.verticesWord parent.vertices ∧ out 42=Capacity.requestsWord parent.requests ∧
    out 43=List.replicate parent.vertices.length true ∧ out 44=List.replicate (2*parent.wire.length) true ∧
    DepthFirst.Code 50 48 tail acc out ∧ WordBound S out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_program (parent : Problem) (tail : List Problem) (acc : List Bool)
    (r : RegisterFile 63) (S : Nat) (size : WordBound S r) (code : DepthFirst.Code 50 48 (parent::tail) acc r) :
    program.Runs (120*(S+1)) r (Post parent tail acc S) := by
  have input : r (readSlots 0)=encodeWord parent.wire++Forest.wire tail := by
    simpa only [readSlots,Matrix.cons_val,Forest.wire,List.map_cons,encodeWords_cons] using code.1
  have lengths := size 50
  rw [show r 50=encodeWord parent.wire++Forest.wire tail from input,List.length_append,encodeWord_length] at lengths
  obtain ⟨first,he1,remaining,word,work,firstBound,frame⟩ := StackRead.runs_program readSlots readSlots_injective
    parent.wire (Forest.wire tail) r S size input
  have source : first.registers (parseSlots 0)=encodeWords [Capacity.verticesWord parent.vertices,Capacity.requestsWord parent.requests] := by
    simpa only [WordConfig.mapState,show parseSlots 0=(40 : Fin 64) by decide,show readSlots 1=(40 : Fin 64) by decide,
      Problem.wire,LocalBounds.inputWord] using word
  have headroom : 2*(first.registers (parseSlots 0)).length≤S := by
    have hword : first.registers (parseSlots 0)=parent.wire := word
    rw [hword]
    omega
  obtain ⟨last,he2,p0,p1,p2,p3,p4,p5,p6,p7,small,parseFrame⟩ :=
    LocalParse.program_runs_saved_bounded parseSlots parseSlots_injective parent.vertices parent.requests S
      first.registers (fun i => firstBound _) source headroom
  have lastBound := InitializeRepeat.framed_bound parseSlots first.registers last.registers S firstBound small parseFrame
  have lastInput : last.registers 40=parent.wire := by
    simpa only [WordConfig.mapState,show parseSlots 0=(40 : Fin 64) by decide,show readSlots 1=(40 : Fin 64) by decide] using p0.trans word
  have lastAgenda : last.registers 50=Forest.wire tail := (parseFrame 50 (by decide)).trans remaining
  have lastAcc : last.registers 48=acc := (parseFrame 48 (by decide)).trans ((frame 48 (by decide)).trans code.2)
  have whole := sequence_eval readProgram parseProgram _ _ _ _ _ he1 he2
  have run : program.Runs (15*(S+1)+100*(S+1)+1) r (Post parent tail acc S) := by
    refine ⟨last.mapState .second,?_,lastInput,?_,?_,?_,?_,⟨lastAgenda,lastAcc⟩,lastBound⟩
    · simpa only [program,readProgram,parseProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · simpa only [WordConfig.mapState,show parseSlots 1=(41 : Fin 64) by decide] using p1
    · simpa only [WordConfig.mapState,show parseSlots 2=(42 : Fin 64) by decide] using p2
    · simpa only [WordConfig.mapState,show parseSlots 3=(43 : Fin 64) by decide] using p3
    · simpa only [WordConfig.mapState,show parseSlots 4=(44 : Fin 64) by decide,show parseSlots 0=(40 : Fin 64) by decide,
        show first.registers 40=parent.wire from word] using p4
  exact run.mono (by omega)

end QuartetApprox.MinCut.Word.TreeFetch
