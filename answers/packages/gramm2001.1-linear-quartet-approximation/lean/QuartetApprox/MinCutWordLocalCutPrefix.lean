module
public import QuartetApprox.MinCutWordLocalCutDefs
public import QuartetApprox.MinCutWordLocalParseBounded
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalCut
open WordProgram

def PrefixPost (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (reference out : RegisterFile 47) : Prop :=
  out 40=reference 40 ∧ WordBound S out ∧ out 0=capacityArray (Capacity.capacity vs qs) ∧
    out 5=List.replicate (LocalBounds.weightBudget vs qs) true ∧ out 17=List.replicate vs.length true ∧
    out 41=Capacity.verticesWord vs ∧ out 42=Capacity.requestsWord qs

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_prefix (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile 47)
    (size : WordBound S r) (source : r 40=LocalBounds.inputWord vs qs)
    (big : storageBound vs.length (LocalBounds.weightBudget vs qs)≤S) :
    prefixProgram.Runs (1500*(S+1)^4) r (PrefixPost vs qs S r) := by
  let W := LocalBounds.weightBudget vs qs
  have headroom : 2*(r (parseSlots 0)).length≤S := by
    have bound : 2*W≤S := (storageBound_basics vs.length W).2.1.trans big
    have eq : r (parseSlots 0)=LocalBounds.inputWord vs qs := by simpa [parseSlots] using source
    rw [eq]
    change W≤S
    omega
  obtain ⟨first,he1,p0,pvs,pqs,pn,pw,p5,p6,p7,small1,frame1⟩ :=
    LocalParse.program_runs_saved_bounded parseSlots parseSlots_injective vs qs S r (fun i => size _)
      (by simpa only [show parseSlots 0=(40 : Fin 48) by decide,LocalBounds.inputWord] using source) headroom
  have firstBound : WordBound S first.registers := InitializeRepeat.framed_bound parseSlots r first.registers S size small1 frame1
  have firstVs : first.registers 41=Capacity.verticesWord vs := by simpa only [show parseSlots 1=(41 : Fin 48) by decide] using pvs
  have firstQs : first.registers 42=Capacity.requestsWord qs := by simpa only [show parseSlots 2=(42 : Fin 48) by decide] using pqs
  have firstN : first.registers 43=List.replicate vs.length true := by simpa only [show parseSlots 3=(43 : Fin 48) by decide] using pn
  have firstW : first.registers 44=List.replicate W true := by
    simpa only [show parseSlots 4=(44 : Fin 48) by decide,show parseSlots 0=(40 : Fin 48) by decide,source,W,LocalBounds.weightBudget] using pw
  have firstSource : first.registers 40=r 40 := by simpa only [show parseSlots 0=(40 : Fin 48) by decide] using p0
  obtain ⟨second,he2,qQs,qVs,qN,qMatrix,small2,frame2⟩ := CapacityMatrix.program_runs_saved
    capacitySlots capacitySlots_injective vs qs W S (LocalBounds.weight_bound vs qs) big first.registers
    (fun i => firstBound _)
    (by simpa only [show capacitySlots 16=(41 : Fin 48) by decide] using firstVs)
    (by simpa only [show capacitySlots 2=(42 : Fin 48) by decide] using firstQs)
    (by simpa only [show capacitySlots 17=(43 : Fin 48) by decide] using firstN)
  have secondBound : WordBound S second.registers := InitializeRepeat.framed_bound capacitySlots
    first.registers second.registers S firstBound small2 frame2
  have secondVs : second.registers 41=Capacity.verticesWord vs := by
    simpa only [show capacitySlots 16=(41 : Fin 48) by decide] using qVs.trans firstVs
  have secondQs : second.registers 42=Capacity.requestsWord qs := by
    simpa only [show capacitySlots 2=(42 : Fin 48) by decide] using qQs.trans firstQs
  have secondN : second.registers 43=List.replicate vs.length true := by
    simpa only [show capacitySlots 17=(43 : Fin 48) by decide] using qN.trans firstN
  have secondW : second.registers 44=List.replicate W true := (frame2 44 (by decide)).trans firstW
  have secondSource : second.registers 40=r 40 := (frame2 40 (by decide)).trans firstSource
  have matrix : second.registers 0=capacityArray (Capacity.capacity vs qs) := by
    simpa only [show capacitySlots 18=(0 : Fin 48) by decide] using qMatrix
  obtain ⟨last,he3,hfixed,lastBound⟩ := runs_fix second.registers S secondBound
  have h23 := sequence_eval capacityProgram fixProgram _ _ _ _ _ he2 he3
  have whole := sequence_eval parseProgram (sequence capacityProgram fixProgram) _ _ _ _ _ he1 h23
  have run : prefixProgram.Runs (100*(S+1)+(1000*(S+1)^4+25*(S+1)+1)+1) r (PrefixPost vs qs S r) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,lastBound,?_,?_,?_,?_,?_⟩
    · simpa only [prefixProgram,parseProgram,capacityProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · simp only [WordConfig.mapState]
      rw [hfixed]
      exact (fixed_frame second.registers 40 (by decide)).trans secondSource
    · simp only [WordConfig.mapState]
      rw [hfixed]
      exact (fixed_frame second.registers 0 (by decide)).trans matrix
    · simp only [WordConfig.mapState]
      rw [hfixed,fixed_weight]
      exact secondW
    · simp only [WordConfig.mapState]
      rw [hfixed,fixed_count]
      exact secondN
    · simp only [WordConfig.mapState]
      rw [hfixed]
      exact (fixed_frame second.registers 41 (by decide)).trans secondVs
    · simp only [WordConfig.mapState]
      rw [hfixed]
      exact (fixed_frame second.registers 42 (by decide)).trans secondQs
  apply run.mono
  have one : 1≤(S+1)^3 := Nat.one_le_pow 3 (S+1) (by omega)
  have linear : S+1≤(S+1)^4 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) one
  omega

end QuartetApprox.MinCut.Word.LocalCut
