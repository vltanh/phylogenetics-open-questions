module
public import QuartetApprox.MinCutWordMaxFlowInitialize
public import QuartetApprox.MinCutWordMaxFlowLoop
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

def program := sequence startProgram loopProgram
def writes : Finset (Fin 32) := startWrites∪loopWrites

def MinimumCode {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (W : Nat)
    (out : RegisterFile 31) : Prop :=
  ∃ f value state,Code W (Flow.Runtime.mk f value (some state)) out ∧
    (Flow.Runtime.mk f value (some state)).Valid c s t ∧ s∈Flow.seen state ∧ t∉Flow.seen state ∧
    value=Flow.cutCapacity c (Flow.seen state) ∧
    ∀ B : Finset (Fin n),s∈B → t∉B → Flow.cutCapacity c (Flow.seen state)≤Flow.cutCapacity c B

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- One fixed finite word program starts from the actual capacity array,
constructs zero flow and residual witnesses, and returns an exact minimum
source-terminal cut after W+1 bounded attempts. -/
theorem runs_program {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n))
    (W S : Nat) (capacityBound : ∀ x y,c x y≤W) (t : Fin n)
    (different : (⟨0,positive⟩ : Fin n)≠t) (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W)
    (r : RegisterFile 31) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (ht : r 24=nodeWord t) :
    program.Runs (4000*(S+1)^5) r (fun out => StreamFrame writes out r ∧ WordBound S out ∧
      MinimumCode c ⟨0,positive⟩ t W out) := by
  let s : Fin n := ⟨0,positive⟩
  obtain ⟨first,he1,hp⟩ := runs_start W S r size big hn hW
  have fixed : ∀ j : Fin 32,j∈({0,5,17,24} : Finset (Fin 32)) → first.registers j=r j := by
    intro j hj
    have outside : ∀ j : Fin 32,j∈({0,5,17,24} : Finset (Fin 32)) → j∉startWrites := by decide
    exact hp.1 j (outside j hj)
  have fuelBound : W+1≤S := by
    have hw : W+1≤ storageBound n W := by unfold storageBound; omega
    exact hw.trans big
  obtain ⟨last,he2,hq⟩ := runs_loop positive c W S (W+1) capacityBound t different
    (Flow.zeroRuntime (Fin n)) sourceBound fuelBound first.registers hp.2.1 big
    ((fixed 0 (by decide)).trans hcap) ((fixed 5 (by decide)).trans hW)
    ((fixed 17 (by decide)).trans hn) ((fixed 24 (by decide)).trans ht) hp.2.2.2
    ⟨Flow.zeroRuntime_valid c s t,hp.2.2.1⟩
  obtain ⟨f,value,state,eq,valid,hs,ht',hvalue,hminimum⟩ := Flow.attempts_zero_minimum
    (List.finRange n) (fun x => by simp) c s t different W sourceBound
  have finalCode : Code W (Flow.Runtime.mk f value (some state)) last.registers := by
    have result := hq.2.2.2
    change Code W (Flow.attempts (List.finRange n) c s t (W+1) (Flow.zeroRuntime (Fin n))) last.registers at result
    rw [eq] at result
    exact result
  have whole := sequence_eval startProgram loopProgram _ _ _ _ _ he1 he2
  have run : program.Runs (150*(S+1)^2+3000*(S+1)^5+1) r
      (fun out => StreamFrame writes out r ∧ WordBound S out ∧ MinimumCode c s t W out) := by
    refine ⟨last.mapState .second,?_,?_,hq.2.1,f,value,state,finalCode,valid,hs,ht',hvalue,hminimum⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using whole
    · intro j hj
      have outside : j∉startWrites ∧ j∉loopWrites := by
        simpa only [writes,Finset.mem_union,not_or] using hj
      exact (hq.1 j outside.2).trans (hp.1 j outside.1)
  apply run.mono
  have one : 1≤(S+1)^3 := Nat.one_le_pow 3 (S+1) (by omega)
  have square : (S+1)^2≤(S+1)^5 := by
    calc
      _ ≤ (S+1)^3*(S+1)^2 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((S+1)^2) one
      _ = _ := by ring
  have positivePower : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
  omega

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 3000000 in
theorem program_finite : Finite (Control program) := by
  letI : Fintype (Control AugmentPath.program) := AugmentPath.programFintype
  letI : Fintype (Control startProgram) := by infer_instance
  letI : Fintype (Control loopProgram) := by infer_instance
  change Finite (SequenceState (Control startProgram) (Control loopProgram))
  infer_instance

end QuartetApprox.MinCut.Word.MaxFlow
