module
public import QuartetApprox.MinCutWordGlobalProgress
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_process {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n)) (W S k : Nat)
    (capacityBound : ∀ x y,c x y≤W) (t : Fin n) (index : t.val=k) (nonzero : 0<t.val)
    (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W) (r : RegisterFile 39)
    (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (ht : r 24=nodeWord t)
    (progress : Progress c ⟨0,positive⟩ k r) :
    processProgram.Runs (4500*(S+1)^5) r (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧
      Progress c ⟨0,positive⟩ (k+1) out) := by
  let s : Fin n := ⟨0,positive⟩
  have different : s≠t := by intro h; have val := congrArg Fin.val h; change 0=t.val at val; omega
  obtain ⟨old,prior,oldWords⟩ := progress
  obtain ⟨first,he1,hp⟩ := MaxFlow.runs_saved flowSlots flowSlots_injective positive c W S capacityBound t different
    sourceBound r size big
    (by simpa only [show flowSlots 0=(0 : Fin 40) by decide] using hcap)
    (by simpa only [show flowSlots 5=(5 : Fin 40) by decide] using hW)
    (by simpa only [show flowSlots 17=(17 : Fin 40) by decide] using hn)
    (by simpa only [show flowSlots 24=(24 : Fin 40) by decide] using ht)
  obtain ⟨next,candidate,paths,value⟩ := candidate_from_minimum c s t W (MaxFlow.localFile flowSlots first.registers) hp.2.2
  have firstPaths : first.registers 2=stateArray next.state := by
    simpa only [MaxFlow.localFile,show flowSlots 2=(2 : Fin 40) by decide] using paths
  have firstValue : first.registers 25=List.replicate next.value true := by
    simpa only [MaxFlow.localFile,show flowSlots 25=(25 : Fin 40) by decide] using value
  have fixedBest : ∀ j : Fin 40,j∈({32,33,34} : Finset (Fin 40)) → first.registers j=r j := by
    intro j hj
    have outside : ∀ j : Fin 40,j∈({32,33,34} : Finset (Fin 40)) → j∉MaxFlow.writes.image flowSlots := by decide
    exact hp.1 j (outside j hj)
  have firstBest : BestWords old first.registers := by
    cases old with
    | none => exact (fixedBest 34 (by decide)).trans oldWords
    | some old =>
      exact ⟨(fixedBest 34 (by decide)).trans oldWords.1,
        (fixedBest 32 (by decide)).trans oldWords.2.1,(fixedBest 33 (by decide)).trans oldWords.2.2⟩
  have positiveS : 1≤S := (storageBound_basics n W).2.2.trans big
  obtain ⟨last,he2,hq⟩ := runs_select old next first.registers S hp.2.1 positiveS firstPaths firstValue firstBest
  have newGood := selected_good c s t k index nonzero old next prior candidate
  have whole := sequence_eval terminalProgram selectProgram _ _ _ _ _ he1 he2
  have run : processProgram.Runs (4000*(S+1)^5+120*(S+1)+1) r
      (fun out => StreamFrame bodyWrites out r ∧ WordBound S out ∧ Progress c s (k+1) out) := by
    refine ⟨last.mapState .second,?_,?_,hq.2.1,some (chosen old next),newGood,hq.2.2⟩
    · simpa only [processProgram,terminalProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · intro j hj
      have outside : j∉MaxFlow.writes.image flowSlots ∧ j∉selectWrites := by
        simpa only [bodyWrites,Finset.mem_union,not_or] using hj
      exact (hq.1 j outside.2).trans (hp.1 j outside.1)
  apply run.mono
  have one : 1≤(S+1)^4 := Nat.one_le_pow 4 (S+1) (by omega)
  have linear : S+1≤(S+1)^5 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) one
  omega

end QuartetApprox.MinCut.Word.Global
