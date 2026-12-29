module
public import QuartetApprox.MinCutWordReachBody
@[expose] public section
namespace QuartetApprox.MinCut.Word.Reach
open WordProgram

def Post {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (s : Fin n)
    (state : Flow.SearchState (Fin n)) (S : Nat) (reference out : RegisterFile 23) : Prop :=
  StreamFrame (streamMutable writes loopSlots 23) out reference ∧ WordBound S out ∧
    Code c f s (Flow.residualSearch (List.finRange n) c f n state) out ∧
      out 23=List.replicate n true ∧ out 21=[] ∧ out 22=[]

set_option maxHeartbeats 3000000 in
theorem runs_search {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (r : RegisterFile 23) (S : Nat) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true)
    (code : Code c f s state r) : program.Runs (800*(S+1)^4) r (Post c f s state S r) := by
  have outside : ∀ j : Fin 24,j∈({0,1,5,17} : Finset (Fin 24)) →
      j∉streamMutable writes loopSlots 23 := by decide
  have updateCode : ∀ old current i word,(i=(23 : Fin 24) ∨ i=loopSlots 1 ∨ i=loopSlots 2) →
      Code c f s old current → Code c f s old (Function.update current i word) := by
    intro old current i word hi hcode
    rcases hi with rfl | rfl | rfl
    all_goals exact Code.update c f s old current _ word (by decide) (by decide) hcode
  have step : ∀ cursor : Nat,cursor < n → ∀ previous current,
      StreamFrame (streamMutable writes loopSlots 23) current r → WordBound S current →
      Code c f s previous current → current (loopSlots 0)=List.replicate n true →
      current 23=List.replicate cursor true → current (loopSlots 2)=[] →
      body.Runs (700*(S+1)^3) current (fun final => StreamFrame writes final current ∧
        WordBound S final ∧ Code c f s (Flow.grow (List.finRange n) c f previous) final) := by
    intro cursor hc previous current frame sz hcode hn' hcursor htemp
    have fixed (j : Fin 24) (hj : j∈({0,1,5,17} : Finset (Fin 24))) : current j=r j :=
      frame j (outside j hj)
    exact runs_body c f W capacityBound skew bound s previous current S sz big
      ((fixed 0 (by decide)).trans hcap) ((fixed 1 (by decide)).trans hflow)
      ((fixed 5 (by decide)).trans hW) hn' hcode
  let next : Nat → Flow.SearchState (Fin n) → Flow.SearchState (Fin n) :=
    fun _ old => Flow.grow (List.finRange n) c f old
  have run := rangeFold_runs body loopSlots loopSlots_injective (23 : Fin 24)
    (by decide) (by decide) (by decide) writes
    (by decide) (by decide) (by decide) (by decide)
    n S (700*(S+1)^3) ((storageBound_basics n W).1.trans big) next state (Code c f s)
    updateCode r hn size code step
  have hp : 1≤(S+1)^3 := Nat.one_le_pow 3 (S+1) (by omega)
  have base : S+1≤(S+1)^4 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) hp
  have budget : S*(700*(S+1)^3+15)+16≤800*(S+1)^4 := by
    calc
      _ ≤ (S+1)*(700*(S+1)^3+15)+16 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ S)) 16
      _ = 700*(S+1)^4+15*(S+1)+16 := by ring
      _ ≤ _ := by omega
  apply (run.mono budget).post
  intro final hpost
  refine ⟨hpost.1,hpost.2.1,?_,hpost.2.2.2.1,hpost.2.2.2.2.1,hpost.2.2.2.2.2⟩
  have finalCode := hpost.2.2.1
  rw [← rangeState_end n next state] at finalCode
  simpa only [next,rangeState_eq c f state n (by omega)] using finalCode

end QuartetApprox.MinCut.Word.Reach
