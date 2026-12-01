module
public import QuartetApprox.MinCutWordTreeBody
public import QuartetApprox.MinCutWordTreeSplit
public import QuartetApprox.MinCutWordTreeForkAgenda
public import QuartetApprox.MinCutWordPartition
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeFork
open WordProgram

def cutSlots : Fin 48 → Fin 64 := Fin.castLE (by decide)
theorem cutSlots_injective : Function.Injective cutSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 64 => k.val) h)
def partitionSlots : Fin 39 → Fin 64 :=
  ![41,42,32,1,2,3,4,52,53,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35]
theorem partitionSlots_injective : Function.Injective partitionSlots := by decide

def cutProgram := LocalCut.program.mapRegisters cutSlots
def partitionProgram := Partition.program.mapRegisters partitionSlots
def program := sequence cutProgram (sequence partitionProgram TreeForkAgenda.program)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem correct (L S : Nat) (budget : LocalStorage.budget L≤S) :
    TreeDispatch.ForkCorrect program L S (13000*(S+1)^6) := by
  intro parent tail acc r bounded size source code reserve large
  have valid := bounded.valid parent (by simp)
  have parentBound := bounded.wire parent (by simp)
  have storage : storageBound parent.vertices.length (LocalBounds.weightBudget parent.vertices parent.requests)≤S :=
    (LocalStorage.input_storage parent.vertices parent.requests L parentBound).trans budget
  obtain ⟨first,he1,firstBound,cutPost,cutFrame⟩ := LocalCut.runs_saved cutSlots cutSlots_injective
    parent.vertices valid.unique parent.requests large S r size
    (by simpa only [show cutSlots 40=(40 : Fin 64) by decide,Problem.wire] using source) storage
  obtain ⟨saved,localSize,vsCode,qsCode,weightCode,nCode,pick,words,good,minimum⟩ := cutPost
  let s : Fin parent.vertices.length := ⟨0,by omega⟩
  obtain ⟨f,search⟩ := good.search
  let left := TreeSplit.child true parent pick.state
  let right := TreeSplit.child false parent pick.state
  have split : parent.Split left right := TreeSplit.certificate parent valid f s pick.state search
    ⟨s,good.source⟩ good.other minimum
  have leftLength : left.wire.length≤parent.wire.length := TreeSplit.child_wire true parent pick.state
  have rightLength : right.wire.length≤parent.wire.length := TreeSplit.child_wire false parent pick.state
  have firstVs : first.registers 41=Capacity.verticesWord parent.vertices := by
    simpa only [LocalCut.localFile,show cutSlots 41=(41 : Fin 64) by decide] using vsCode
  have firstQs : first.registers 42=Capacity.requestsWord parent.requests := by
    simpa only [LocalCut.localFile,show cutSlots 42=(42 : Fin 64) by decide] using qsCode
  have firstPaths : first.registers 32=stateArray pick.state := by
    simpa only [Global.BestWords,Global.localFile,LocalCut.localFile,
      show LocalCut.globalSlots 32=(32 : Fin 48) by decide,show cutSlots 32=(32 : Fin 64) by decide] using words.2.1
  have firstSource : first.registers 40=parent.wire := by
    simpa only [LocalCut.localFile,show cutSlots 40=(40 : Fin 64) by decide] using saved.trans source
  have firstCode : DepthFirst.Code 50 48 tail acc first.registers :=
    ⟨(cutFrame 50 (by decide)).trans code.1,(cutFrame 48 (by decide)).trans code.2⟩
  have room : (Partition.childInput parent.vertices parent.requests).length≤S := by
    have h := firstBound 40
    rw [firstSource] at h
    simpa only [Problem.wire,LocalBounds.inputWord,Partition.childInput] using h
  obtain ⟨second,he2,keptVs,keptQs,keptPaths,leftCode,rightCode,inside,partitionFrame⟩ :=
    Partition.program_runs_cut_saved partitionSlots partitionSlots_injective parent.vertices pick.state parent.requests S
      first.registers (fun i => firstBound _)
      (by simpa only [show partitionSlots 0=(41 : Fin 64) by decide] using firstVs)
      (by simpa only [show partitionSlots 1=(42 : Fin 64) by decide] using firstQs)
      (by simpa only [show partitionSlots 2=(32 : Fin 64) by decide] using firstPaths) room
  have secondBound : WordBound S second.registers := InitializeRepeat.framed_bound partitionSlots
    first.registers second.registers S firstBound inside partitionFrame
  have secondLeft : second.registers 52=left.wire := by
    simpa only [show partitionSlots 7=(52 : Fin 64) by decide,left,TreeSplit.child,Problem.wire,LocalBounds.inputWord,
      Partition.childInput,Partition.filterRequests_eq_restrict] using leftCode
  have secondRight : second.registers 53=right.wire := by
    simpa only [show partitionSlots 8=(53 : Fin 64) by decide,right,TreeSplit.child,Problem.wire,LocalBounds.inputWord,
      Partition.childInput,Partition.filterRequests_eq_restrict] using rightCode
  have secondCode : DepthFirst.Code 50 48 tail acc second.registers :=
    ⟨(partitionFrame 50 (by decide)).trans firstCode.1,(partitionFrame 48 (by decide)).trans firstCode.2⟩
  obtain ⟨last,he3,lastCode,lastBound⟩ := TreeForkAgenda.runs_program L S parent left right tail acc split leftLength rightLength
    bounded budget second.registers secondBound secondLeft secondRight secondCode reserve
  have h23 := sequence_eval partitionProgram TreeForkAgenda.program _ _ _ _ _ he2 he3
  have whole := sequence_eval cutProgram (sequence partitionProgram TreeForkAgenda.program) _ _ _ _ _ he1 h23
  have run : program.Runs (9000*(S+1)^6+(2500*(S+1)^3+40*(S+1)+1)+1) r
      (fun out => ∃ after next,Forest.Step parent tail acc after next ∧ DepthFirst.Code 50 48 after next out ∧ WordBound S out) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,left::right::tail,false::acc,
      Forest.Step.split left right split leftLength rightLength,lastCode,lastBound⟩
    simpa only [program,cutProgram,partitionProgram,WordProgram.sequence,WordConfig.mapState] using whole
  apply run.mono
  have one : 1≤(S+1)^3 := Nat.one_le_pow 3 (S+1) (by omega)
  have cube : (S+1)^3≤(S+1)^6 := by
    calc
      _ ≤ (S+1)^3*(S+1)^3 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((S+1)^3) one
      _ = _ := by ring
  have squarePositive : 1≤(S+1)^2 := Nat.one_le_pow 2 (S+1) (by omega)
  have linear : S+1≤(S+1)^3 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) squarePositive
  omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 30000 in
set_option maxHeartbeats 5000000 in
theorem program_finite : Finite (Control program) := by
  letI : Fintype (Control LocalCut.program) := LocalCut.programFintype
  letI : Finite (Control Partition.program) := Partition.program_finite
  letI : Fintype (Control Partition.program) := Fintype.ofFinite _
  letI : Fintype (Control TreeForkAgenda.program) := by infer_instance
  change Finite (SequenceState (Control cutProgram) (SequenceState (Control partitionProgram) (Control TreeForkAgenda.program)))
  infer_instance

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

end QuartetApprox.MinCut.Word.TreeFork
