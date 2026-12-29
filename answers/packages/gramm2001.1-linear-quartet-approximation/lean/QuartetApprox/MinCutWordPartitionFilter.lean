module
public import QuartetApprox.MinCutWordPartitionFilterLoop
public import QuartetApprox.MinCutWordPartitionOps
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def sourceCopy : Fin 3 → Fin 21 := ![1,3,18]
def resultMove : Fin 2 → Fin 21 := ![20,2]
theorem sourceCopy_injective : Function.Injective sourceCopy := by decide
theorem resultMove_injective : Function.Injective resultMove := by decide

def program := sequence (clearProgram (20 : Fin 21)) (sequence (copyProgram sourceCopy)
  (sequence loopProgram (sequence (clearProgram (2 : Fin 21)) (addProgram resultMove))))

theorem program_runs (vs : List Nat) (qs : List (Request Nat)) (S : Nat)
    (r : RegisterFile 20) (small : WordBound S r) (vertices : r 0=Capacity.verticesWord vs)
    (source : r 1=Capacity.requestsWord qs) :
    program.Runs (1000*(S+1)^3) r (fun final => final 0=r 0 ∧
      final 2=Capacity.requestsWord (Partition.filterRequests vs qs) ∧ WordBound S final) := by
  let r1 := Function.update r (20 : Fin 21) []
  let r2 := copyRegisters sourceCopy r1
  have h1 := eval_clearProgram (20 : Fin 21) r
  have h2 := copyProgram_eval sourceCopy sourceCopy_injective r1
  have b1 : WordBound S r1 := small.update _ _ _ [] (by simp)
  have b2 : WordBound S r2 := AugmentMatrix.copy_bound sourceCopy r1 S b1
  have setup0 : r2 0=Capacity.verticesWord vs := by simpa [r2,copyRegisters,sourceCopy,r1] using vertices
  have setup3 : r2 3=Capacity.requestsWord qs := by simpa [r2,copyRegisters,sourceCopy,r1] using source
  have setup20 : r2 20=[] := by simp [r2,copyRegisters,sourceCopy,r1]
  have qsSize : (Capacity.requestsWord qs).length≤S := by simpa only [source] using small 1
  obtain ⟨r3,h3,p3⟩ := loop_runs vs qs [] S r2 b2 setup0 setup3 setup20 (by simpa using qsSize)
  let r4 := Function.update r3.registers (2 : Fin 21) []
  have h4 := eval_clearProgram (2 : Fin 21) r3.registers
  have b4 : WordBound S r4 := p3.2.2.2.update _ _ _ [] (by simp)
  have revCode : r4 20=(Capacity.requestsWord (Partition.filterRequests vs qs)).reverse := by
    simpa [r4] using p3.2.2.1
  let r5 := moveRegisters resultMove (Capacity.requestsWord (Partition.filterRequests vs qs)).reverse [] r4
  have h5 := eval_move resultMove resultMove_injective _ [] r4 revCode (by simp [r4,resultMove])
  have b5 : WordBound S r5 := (b4.update _ _ _ [] (by simp)).update _ _ _ _ (by
    have := b4 20; rw [revCode] at this; simpa using this)
  have hall := sequence_eval (clearProgram (20 : Fin 21)) _ _ _ _ _ _ h1
    (sequence_eval (copyProgram sourceCopy) _ _ _ _ _ _ h2
      (sequence_eval loopProgram _ _ _ _ _ _ h3
        (sequence_eval (clearProgram (2 : Fin 21)) (addProgram resultMove) _ _ _ _ _ h4 h5)))
  let budget := (r 20).length+2+((r1 3).length+(r1 18).length+7*(r1 1).length+10+
    (800*(S+1)^2*qs.length+2+((r3.registers 2).length+2+(2*(Capacity.requestsWord (Partition.filterRequests vs qs)).reverse.length+2)+1)+1)+1)+1
  have whole : program.Runs budget r (fun final => final 0=r 0 ∧
      final 2=Capacity.requestsWord (Partition.filterRequests vs qs) ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second (.second .halt))),r5⟩,?_,?_,?_,b5⟩
    · simpa only [program,budget,WordProgram.sequence,WordConfig.mapState,sourceCopy,Matrix.cons_val,clearProgram] using hall
    · simpa [r5,moveRegisters,resultMove,r4,r2,copyRegisters,sourceCopy,r1] using p3.1
    · simp [r5,moveRegisters,resultMove]
  apply whole.mono
  have nS : qs.length≤S := by
    have h := encodeWords_length_ge (qs.map TreeWordLocalInput.requestWord)
    simpa only [Capacity.requestsWord,List.length_map] using h.trans qsSize
  have a := small 20
  have b : (r1 3).length≤S := b1 3
  have c : (r1 18).length≤S := b1 18
  have d : (r1 1).length≤S := b1 1
  have f := p3.2.2.2 2
  have g : (Capacity.requestsWord (Partition.filterRequests vs qs)).length≤S :=
    (Partition.filterRequests_code_length vs qs).trans qsSize
  have mult := Nat.mul_le_mul_left (800*(S+1)^2) nS
  dsimp only [budget]
  simp only [List.length_reverse]
  nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3)]

theorem program_runs_saved {K : Nat} (slot : Fin 21 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 21,(r (slot i)).length≤S)
    (vertices : r (slot 0)=Capacity.verticesWord vs) (source : r (slot 1)=Capacity.requestsWord qs) :
    (program.mapRegisters slot).Runs (1000*(S+1)^3) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 2)=Capacity.requestsWord (Partition.filterRequests vs qs) ∧
      (∀ i : Fin 21,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 20 := fun i => r (slot i)
  obtain ⟨final,he,hp⟩ := program_runs vs qs S localFile small vertices source
  have hmap := eval_mapRegisters program slot hi r (1000*(S+1)^3) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hmap
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hmap
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1
  · intro i; simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2 i
  · intro j hj; exact Function.extend_apply' _ _ _ hj

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control PartitionMember.program) := PartitionMember.program_finite
  letI : Fintype (Control PartitionMember.program) := Fintype.ofFinite _
  letI : Finite (Control CapacityDecode.program) := CapacityDecode.program_finite
  letI : Fintype (Control CapacityDecode.program) := Fintype.ofFinite _
  unfold program loopProgram body parse gate test check emit
  infer_instance

end QuartetApprox.MinCut.Word.PartitionFilter
