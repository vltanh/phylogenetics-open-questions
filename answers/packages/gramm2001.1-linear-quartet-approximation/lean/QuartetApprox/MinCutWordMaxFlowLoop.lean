module
public import QuartetApprox.MinCutWordMaxFlowAttempt
public import QuartetApprox.MinCutWordMaxFlowMath
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

def flowLoopSlots : Fin 3 → Fin 32 := ![27,28,29]
theorem flowLoopSlots_injective : Function.Injective flowLoopSlots := by decide
def loopProgram := rangeProgram attemptProgram flowLoopSlots (30 : Fin 32)
def loopWrites := streamMutable attemptWrites flowLoopSlots (30 : Fin 32)

def ValidCode {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (W : Nat)
    (old : Flow.Runtime (Fin n)) (r : RegisterFile 31) : Prop := old.Valid c s t ∧ Code W old r

def LoopPost {n : Nat} (c : Flow.Capacity (Fin n)) (s t : Fin n) (W S fuel : Nat)
    (old : Flow.Runtime (Fin n)) (reference out : RegisterFile 31) : Prop :=
  StreamFrame loopWrites out reference ∧ WordBound S out ∧
    ValidCode c s t W (Flow.attempts (List.finRange n) c s t fuel old) out

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_loop {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n))
    (W S fuel : Nat) (capacityBound : ∀ x y,c x y≤W) (t : Fin n) (different : (⟨0,positive⟩ : Fin n)≠t)
    (old : Flow.Runtime (Fin n)) (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W) (fuelBound : fuel≤S)
    (r : RegisterFile 31) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (ht : r 24=nodeWord t)
    (hfuel : r 27=List.replicate fuel true) (code : ValidCode c ⟨0,positive⟩ t W old r) :
    loopProgram.Runs (3000*(S+1)^5) r (LoopPost c ⟨0,positive⟩ t W S fuel old r) := by
  let s : Fin n := ⟨0,positive⟩
  have updateCode : ∀ state current i word,(i=(30 : Fin 32) ∨ i=flowLoopSlots 1 ∨ i=flowLoopSlots 2) →
      ValidCode c s t W state current → ValidCode c s t W state (Function.update current i word) := by
    intro state current i word hi hcode
    refine ⟨hcode.1,?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Code.update W state current 30 word (by decide) (by decide) (by decide) (by decide) (by decide) hcode.2
    · exact Code.update W state current (flowLoopSlots 1) word (by decide) (by decide) (by decide) (by decide) (by decide) hcode.2
    · exact Code.update W state current (flowLoopSlots 2) word (by decide) (by decide) (by decide) (by decide) (by decide) hcode.2
  have step : ∀ cursor : Nat,cursor<fuel → ∀ previous current,
      StreamFrame loopWrites current r → WordBound S current → ValidCode c s t W previous current →
      current (flowLoopSlots 0)=List.replicate fuel true → current 30=List.replicate cursor true →
      current (flowLoopSlots 2)=[] →
      attemptProgram.Runs (2500*(S+1)^4) current (fun final => StreamFrame attemptWrites final current ∧
        WordBound S final ∧ ValidCode c s t W (Flow.attempt (List.finRange n) c s t previous) final) := by
    intro cursor hc previous current frame sz hcode hfuel' hcursor htemp
    have fixed : ∀ j : Fin 32,j∈({0,5,17,24} : Finset (Fin 32)) → current j=r j := by
      intro j hj
      have outside : ∀ j : Fin 32,j∈({0,5,17,24} : Finset (Fin 32)) → j∉loopWrites := by decide
      exact frame j (outside j hj)
    have run := runs_attempt positive c W S capacityBound t previous hcode.1 sourceBound current sz big
      ((fixed 0 (by decide)).trans hcap) ((fixed 5 (by decide)).trans hW)
      ((fixed 17 (by decide)).trans hn) ((fixed 24 (by decide)).trans ht) hcode.2
    exact run.post (fun final hp => ⟨hp.1,hp.2.1,
      Flow.attempt_valid (List.finRange n) (fun x => by simp) c s t different previous hcode.1,hp.2.2⟩)
  let next : Nat → Flow.Runtime (Fin n) → Flow.Runtime (Fin n) :=
    fun _ previous => Flow.attempt (List.finRange n) c s t previous
  have run := rangeFold_runs attemptProgram flowLoopSlots flowLoopSlots_injective (30 : Fin 32)
    (by decide) (by decide) (by decide) attemptWrites
    (by decide) (by decide) (by decide) (by decide)
    fuel S (2500*(S+1)^4) fuelBound next old (ValidCode c s t W) updateCode r hfuel size code step
  have one : 1≤(S+1)^4 := Nat.one_le_pow 4 (S+1) (by omega)
  have linear : S+1≤(S+1)^5 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) one
  have budget : S*(2500*(S+1)^4+15)+16≤3000*(S+1)^5 := by
    calc
      _ ≤ (S+1)*(2500*(S+1)^4+15)+16 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ S)) 16
      _ = 2500*(S+1)^5+15*(S+1)+16 := by ring
      _ ≤ _ := by omega
  apply (run.mono budget).post
  intro out hp
  refine ⟨hp.1,hp.2.1,?_⟩
  have finalCode := hp.2.2.1
  rw [← rangeState_end fuel next old] at finalCode
  simpa only [next,Flow.range_attempts_eq (List.finRange n) c s t fuel fuel (by omega) old] using finalCode

end QuartetApprox.MinCut.Word.MaxFlow
