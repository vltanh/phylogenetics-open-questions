module
public import QuartetApprox.MinCutWordTreeIO
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeEvaluate
open WordProgram
variable {Q : Type}

def loopProgram (P : WordProgram 63 Q) := DepthFirst.program P (50 : Fin 64)
def program (P : WordProgram 63 Q) := sequence TreeIO.startProgram
  (sequence (loopProgram P) TreeIO.finishProgram)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem runs_program (P : WordProgram 63 Q) (parent : Problem) (valid : parent.Valid) (S T : Nat)
    (body : DepthFirst.BodyCorrect P 50 48 parent.wire.length S T)
    (r : RegisterFile 63) (size : WordBound S r) (input : r 0=parent.wire)
    (empty49 : r 49=[]) (empty50 : r 50=[]) (empty48 : r 48=[])
    (big : LocalStorage.budget parent.wire.length≤S) :
    (program P).Runs (2*parent.wire.length*(T+3)+20*(S+1)+4) r
      (fun out => ∃ t : Tree Nat,parent.Solution t ∧ out 0=outputCode t ∧ WordBound S out) := by
  have stackSpace : (encodeWord parent.wire).length≤S := by
    rw [encodeWord_length]
    exact (LocalStorage.budget_linear parent.wire.length).trans big
  obtain ⟨first,he1,firstCode,firstBound⟩ := TreeIO.runs_start parent r S size input empty49 empty50 empty48 stackSpace
  have bounded : Forest.Bounded parent.wire.length [parent] := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      have eq : p=parent := by simpa only [List.mem_singleton] using hp
      exact eq ▸ valid
    · intro p hp
      have eq : p=parent := by simpa only [List.mem_singleton] using hp
      subst p
      exact le_rfl
    · simpa only [Forest.vertices,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
        Problem.wire] using LocalStorage.count_bound parent.vertices parent.requests
  have reserve : ([] : List Bool).length+Forest.codeSize [parent]≤S := by
    simpa only [List.length_nil,Forest.codeSize,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add] using
      (Problem.codeSize_bound parent parent.wire.length le_rfl).trans big
  obtain ⟨middle,he2,middlePost⟩ := DepthFirst.runs_loop P 50 48 parent.wire.length S T body [parent] []
    first.registers bounded firstBound firstCode reserve
  obtain ⟨trees,solutions,result⟩ := middlePost.2.2
  have singleton : ∃ t : Tree Nat,trees=[t] ∧ parent.Solution t := by
    cases trees with
    | nil => cases solutions
    | cons t ts =>
      cases solutions with
      | cons ht tail =>
        cases tail
        exact ⟨t,rfl,ht⟩
  obtain ⟨t,treesEq,solution⟩ := singleton
  have reversed : middle.registers 48=(outputCode t).reverse := by
    simpa only [treesEq,Forest.code,List.flatMap_cons,List.flatMap_nil,List.append_nil] using result
  obtain ⟨last,he3,output,lastBound⟩ := TreeIO.runs_finish (outputCode t) middle.registers S middlePost.2.1 reversed
  have h23 := sequence_eval (loopProgram P) TreeIO.finishProgram _ _ _ _ _ he2 he3
  have whole := sequence_eval TreeIO.startProgram (sequence (loopProgram P) TreeIO.finishProgram) _ _ _ _ _ he1 h23
  have run : (program P).Runs
      (10*(S+1)+(2*parent.wire.length*(T+3)+2+10*(S+1)+1)+1) r
      (fun out => ∃ t : Tree Nat,parent.Solution t ∧ out 0=outputCode t ∧ WordBound S out) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,t,solution,output,lastBound⟩
    simpa only [program,loopProgram,WordProgram.sequence,WordConfig.mapState] using whole
  exact run.mono (by omega)

set_option maxRecDepth 10000 in
theorem program_finite (P : WordProgram 63 Q) [Fintype Q] : Finite (Control (program P)) := by infer_instance

end QuartetApprox.MinCut.Word.TreeEvaluate
