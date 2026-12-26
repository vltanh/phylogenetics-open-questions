module
public import QuartetApprox.MinCutWordCapacityLoops
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityMatrix
open WordProgram
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def initializeSlots : Fin 9 → Fin 27 := ![17,15,18,0,1,3,4,5,6]
theorem initializeSlots_injective : Function.Injective initializeSlots := by decide
def initializeProgram := InitializeMatrix.program.mapRegisters initializeSlots

/-- Build the complete graph from actual source vertices and requests.
An actual zero matrix is initialized, then every cell is computed by two
literal position loops and actual request/array instructions. -/
def program := sequence (clearProgram (15 : Fin 27)) (sequence initializeProgram CapacityLoops.program)

theorem storage_zero_le (n W : Nat) : storageBound n 0 ≤ storageBound n W := by
  unfold storageBound
  nlinarith [Nat.zero_le (n*n*W)]

theorem zero_code (n : Nat) : flowArray 0 (fun _ _ : Fin n => 0)=matrixArray (fun _ _ : Fin n => ([] : List Bool)) := by
  simp [flowArray,Flow.encodedFlow]

theorem target_code (vs : List Nat) (qs : List (Request Nat)) :
    matrixArray (CapacityCell.target vs qs)=capacityArray (Capacity.capacity vs qs) := rfl

theorem program_runs (vs : List Nat) (qs : List (Request Nat)) (W S : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) (storage : storageBound vs.length W≤S)
    (r : RegisterFile 26) (small : WordBound S r) (vertices : r 16=Capacity.verticesWord vs)
    (requests : r 2=Capacity.requestsWord qs) (count : r 17=List.replicate vs.length true) :
    program.Runs (1000*(S+1)^4) r (fun final => final 2=r 2 ∧ final 16=r 16 ∧ final 17=r 17 ∧
      final 18=capacityArray (Capacity.capacity vs qs) ∧ WordBound S final) := by
  let cleared := Function.update r (15 : Fin 27) []
  have hclear := eval_clearProgram (15 : Fin 27) r
  have b0 : WordBound S cleared := WordBound.update S r small 15 [] (by simp)
  have hcount : cleared 17=List.replicate vs.length true := by simpa [cleared] using count
  obtain ⟨first,hfirst,hp⟩ := InitializeMatrix.program_runs_saved initializeSlots initializeSlots_injective
    vs.length 0 S ((storage_zero_le vs.length W).trans storage) cleared
    (fun i => b0 (initializeSlots i)) hcount (Function.update_self _ _ _)
  have b1 := InitializeRepeat.framed_bound initializeSlots cleared first.registers S b0 hp.2.2.2.1 hp.2.2.2.2
  have firstVertices : first.registers 16=Capacity.verticesWord vs := (hp.2.2.2.2 16 (by decide)).trans
    (by simpa [cleared] using vertices)
  have firstRequests : first.registers 2=Capacity.requestsWord qs := (hp.2.2.2.2 2 (by decide)).trans
    (by simpa [cleared] using requests)
  have firstCount : first.registers 17=List.replicate vs.length true := hp.1.trans hcount
  have firstCode : CapacityCell.Code W (fun _ _ : Fin vs.length => ([] : List Bool)) first.registers := by
    refine ⟨?_,by intro u v; simp⟩
    exact hp.2.2.1.trans (zero_code vs.length)
  obtain ⟨last,hlast,hq⟩ := CapacityLoops.program_runs vs qs W S weight storage _ first.registers b1
    firstVertices firstRequests firstCount firstCode
  have hlast := sequence_eval initializeProgram CapacityLoops.program _ _ _ _ _ hfirst hlast
  have hall := sequence_eval (clearProgram (15 : Fin 27)) (sequence initializeProgram CapacityLoops.program) _ _ _ _ _ hclear hlast
  have hr : program.Runs ((r 15).length+2+(100*(S+1)^2+700*(S+1)^4+1)+1) r
      (fun final => final 2=r 2 ∧ final 16=r 16 ∧ final 17=r 17 ∧
        final 18=capacityArray (Capacity.capacity vs qs) ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,?_,?_,?_,hq.2.1⟩
    · simpa only [program,initializeProgram,WordProgram.sequence,WordConfig.mapState,clearProgram] using hall
    · exact (hq.1 2 (by decide)).trans ((hp.2.2.2.2 2 (by decide)).trans (by simp [cleared]))
    · exact (hq.1 16 (by decide)).trans ((hp.2.2.2.2 16 (by decide)).trans (by simp [cleared]))
    · exact (hq.1 17 (by decide)).trans (hp.1.trans (by simp [cleared,initializeSlots]))
    · exact hq.2.2.1.trans (target_code vs qs)
  exact hr.mono (by have h15 := small 15; nlinarith [Nat.zero_le (S^2),Nat.zero_le (S^3),Nat.zero_le (S^4)])

/-- Caller contract for the literal requests-to-graph boundary. Local2 is
saved requests,16 saved original vertex labels,17 saved unary n,18 output
capacity matrix; every outside caller word is preserved. -/
theorem program_runs_saved {K : Nat} (slot : Fin 27 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (qs : List (Request Nat)) (W S : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) (storage : storageBound vs.length W≤S)
    (r : RegisterFile K) (small : ∀ i : Fin 27,(r (slot i)).length≤S)
    (vertices : r (slot 16)=Capacity.verticesWord vs) (requests : r (slot 2)=Capacity.requestsWord qs)
    (count : r (slot 17)=List.replicate vs.length true) :
    (program.mapRegisters slot).Runs (1000*(S+1)^4) r (fun final => final (slot 2)=r (slot 2) ∧
      final (slot 16)=r (slot 16) ∧ final (slot 17)=r (slot 17) ∧
      final (slot 18)=capacityArray (Capacity.capacity vs qs) ∧
      (∀ i : Fin 27,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 26 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs vs qs W S weight storage localFile small vertices requests count
  have hp := eval_mapRegisters program slot hi r (1000*(S+1)^4) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control CapacityLoops.program) := CapacityLoops.program_finite
  letI : Fintype (Control CapacityLoops.program) := Fintype.ofFinite _
  infer_instance

end QuartetApprox.MinCut.Word.CapacityMatrix
