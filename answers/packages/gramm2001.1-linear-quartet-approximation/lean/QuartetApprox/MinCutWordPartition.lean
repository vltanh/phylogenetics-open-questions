module
public import QuartetApprox.MinCutWordPartitionPack
@[expose] public section
namespace QuartetApprox.MinCut.Word.Partition
open WordProgram

/-- Literal stable partition into two self-contained local solver inputs.
Every endpoint membership test scans actual decoded Nat labels. Original
weights and request records survive unchanged. The fixed storage bound is
preserved and is not multiplied at each recursive call. -/
theorem program_runs (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat))
    (S : Nat) (r : RegisterFile 38) (small : WordBound S r)
    (vertices : r 0=Capacity.verticesWord vs) (requests : r 1=Capacity.requestsWord qs)
    (sourcePaths : r 2=encodeWords paths) (lengths : paths.length=vs.length)
    (room : (childInput vs qs).length≤S) :
    program.Runs (2500*(S+1)^3) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 7=childInput (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs) ∧
      final 8=childInput (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs) ∧ WordBound S final) := by
  obtain ⟨r1,h1,p1⟩ := vertexStage_runs vs paths qs S r small vertices requests sourcePaths lengths
  obtain ⟨r2,h2,p2⟩ := requestsStage_runs vs paths qs S r1.registers p1
  obtain ⟨last,h3,p3⟩ := packPair_runs vs paths qs S r2.registers p2 room
  have hall := sequence_eval vertexStage _ _ _ _ _ _ h1 (sequence_eval requestsStage packPair _ _ _ _ _ h2 h3)
  have whole : program.Runs (100*(S+1)^2+(2200*(S+1)^3+120*(S+1)+1)+1) r
      (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
        final 7=childInput (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs) ∧
        final 8=childInput (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs) ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => .second (.second q)),hall,?_,?_,?_,p3.2.2.2.1,p3.2.2.2.2.1,p3.2.2.2.2.2⟩
    · exact p3.1.trans (p2.vertices.trans vertices.symm)
    · exact p3.2.1.trans (p2.requests.trans requests.symm)
    · exact p3.2.2.1.trans (p2.pathCode.trans sourcePaths.symm)
  exact whole.mono (by nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3)])

theorem program_runs_saved {K : Nat} (slot : Fin 39 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (paths : List (List Bool)) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 39,(r (slot i)).length≤S)
    (vertices : r (slot 0)=Capacity.verticesWord vs) (requests : r (slot 1)=Capacity.requestsWord qs)
    (sourcePaths : r (slot 2)=encodeWords paths) (lengths : paths.length=vs.length)
    (room : (childInput vs qs).length≤S) :
    (program.mapRegisters slot).Runs (2500*(S+1)^3) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧ final (slot 2)=r (slot 2) ∧
      final (slot 7)=childInput (selectVertices true vs paths) (filterRequests (selectVertices true vs paths) qs) ∧
      final (slot 8)=childInput (selectVertices false vs paths) (filterRequests (selectVertices false vs paths) qs) ∧
      (∀ i : Fin 39,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 38 := fun i => r (slot i)
  obtain ⟨final,he,hp⟩ := program_runs vs paths qs S localFile small vertices requests sourcePaths lengths room
  have hmap := eval_mapRegisters program slot hi r (2500*(S+1)^3) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hmap
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hmap
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2.1
  · intro i; simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2.2 i
  · intro j hj; exact Function.extend_apply' _ _ _ hj

/-- The same actual program with the exact original residual-search array
as input. Its label lists and requests are suitable for the checked
recursive min-cut solver without changing the vertex model. -/
theorem program_runs_cut_saved {K : Nat} (slot : Fin 39 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (state : Flow.SearchState (Fin vs.length)) (qs : List (Request Nat)) (S : Nat)
    (r : RegisterFile K) (small : ∀ i : Fin 39,(r (slot i)).length≤S)
    (vertices : r (slot 0)=Capacity.verticesWord vs) (requests : r (slot 1)=Capacity.requestsWord qs)
    (sourcePaths : r (slot 2)=stateArray state) (room : (childInput vs qs).length≤S) :
    (program.mapRegisters slot).Runs (2500*(S+1)^3) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧ final (slot 2)=r (slot 2) ∧
      final (slot 7)=childInput (selectedLabels true vs state) (MinCut.restrictRequests (selectedLabels true vs state).toFinset qs) ∧
      final (slot 8)=childInput (selectedLabels false vs state) (MinCut.restrictRequests (selectedLabels false vs state).toFinset qs) ∧
      (∀ i : Fin 39,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  simpa only [selectedLabels,filterRequests_eq_restrict] using program_runs_saved slot hi vs
    ((List.finRange vs.length).map (stateWord state)) qs S r small vertices requests sourcePaths
    (by simp) room

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control PartitionVertex.program) := PartitionVertex.program_finite
  letI : Fintype (Control PartitionVertex.program) := Fintype.ofFinite _
  letI : Finite (Control PartitionFilter.program) := PartitionFilter.program_finite
  letI : Fintype (Control PartitionFilter.program) := Fintype.ofFinite _
  letI : Finite (Control PartitionPrepend.program) := PartitionPrepend.program_finite
  letI : Fintype (Control PartitionPrepend.program) := Fintype.ofFinite _
  unfold program vertexStage requestsStage filterStage packPair packStage
  infer_instance

end QuartetApprox.MinCut.Word.Partition
