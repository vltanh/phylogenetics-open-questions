module
public import QuartetApprox.MinCutWordLocalCutPrefix
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalCut
open WordProgram

def Post (vs : List Nat) (qs : List (Request Nat)) (large : 2≤vs.length) (S : Nat)
    (reference out : RegisterFile 47) : Prop :=
  out 40=reference 40 ∧ WordBound S out ∧ out 41=Capacity.verticesWord vs ∧ out 42=Capacity.requestsWord qs ∧
    out 5=List.replicate (LocalBounds.weightBudget vs qs) true ∧ out 17=List.replicate vs.length true ∧
    Global.MinimumCode (Capacity.capacity vs qs) ⟨0,by omega⟩ (Global.localFile globalSlots out)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The complete bytes-to-minimum-cut program parses the actual local
problem, constructs its capacity graph and computes a global minimum cut.
Neither a graph matrix nor any solver answer is supplied as input. -/
theorem runs_program (vs : List Nat) (nodup : vs.Nodup) (qs : List (Request Nat)) (large : 2≤vs.length)
    (S : Nat) (r : RegisterFile 47) (size : WordBound S r) (source : r 40=LocalBounds.inputWord vs qs)
    (big : storageBound vs.length (LocalBounds.weightBudget vs qs)≤S) :
    program.Runs (9000*(S+1)^6) r (Post vs qs large S r) := by
  let W := LocalBounds.weightBudget vs qs
  obtain ⟨first,he1,hp⟩ := runs_prefix vs qs S r size source big
  obtain ⟨last,he2,hq⟩ := Global.runs_saved globalSlots globalSlots_injective large
    (Capacity.capacity vs qs) W S (LocalBounds.capacity_symmetric vs qs) (LocalBounds.capacity_bounded vs qs)
    (LocalBounds.source_bounded vs nodup qs ⟨0,by omega⟩) first.registers hp.2.1 big
    (by simpa only [show globalSlots 0=(0 : Fin 48) by decide] using hp.2.2.1)
    (by simpa only [show globalSlots 5=(5 : Fin 48) by decide] using hp.2.2.2.1)
    (by simpa only [show globalSlots 17=(17 : Fin 48) by decide] using hp.2.2.2.2.1)
  have fixed : ∀ j : Fin 48,j∈({5,17,40,41,42} : Finset (Fin 48)) → last.registers j=first.registers j := by
    intro j hj
    have outside : ∀ j : Fin 48,j∈({5,17,40,41,42} : Finset (Fin 48)) → j∉Global.writes.image globalSlots := by decide
    exact hq.1 j (outside j hj)
  have whole := sequence_eval prefixProgram globalProgram _ _ _ _ _ he1 he2
  have run : program.Runs (1500*(S+1)^4+6500*(S+1)^6+1) r (Post vs qs large S r) := by
    refine ⟨last.mapState .second,?_,?_,hq.2.1,?_,?_,?_,?_,?_⟩
    · simpa only [program,globalProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · exact (fixed 40 (by decide)).trans hp.1
    · exact (fixed 41 (by decide)).trans hp.2.2.2.2.2.1
    · exact (fixed 42 (by decide)).trans hp.2.2.2.2.2.2
    · exact (fixed 5 (by decide)).trans hp.2.2.2.1
    · exact (fixed 17 (by decide)).trans hp.2.2.2.2.1
    · exact hq.2.2
  apply run.mono
  have one : 1≤(S+1)^2 := Nat.one_le_pow 2 (S+1) (by omega)
  have fourth : (S+1)^4≤(S+1)^6 := by
    calc
      _ ≤ (S+1)^2*(S+1)^4 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((S+1)^4) one
      _ = _ := by ring
  have positive : 1≤(S+1)^6 := Nat.one_le_pow 6 (S+1) (by omega)
  omega

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 20000 in
set_option maxHeartbeats 3000000 in
theorem program_finite : Finite (Control program) := by
  letI : Fintype (Control Global.program) := Global.programFintype
  letI : Finite (Control CapacityMatrix.program) := CapacityMatrix.program_finite
  letI : Fintype (Control CapacityMatrix.program) := Fintype.ofFinite _
  letI : Fintype (Control prefixProgram) := by infer_instance
  change Finite (SequenceState (Control prefixProgram) (Control globalProgram))
  infer_instance

end QuartetApprox.MinCut.Word.LocalCut
