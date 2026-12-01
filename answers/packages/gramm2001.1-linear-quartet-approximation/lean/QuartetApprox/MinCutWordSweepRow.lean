module
public import QuartetApprox.MinCutWordSweepData
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def rowSlots : Fin 3 → Fin 21 := ![17,18,20]
theorem rowSlots_injective : Function.Injective rowSlots := by decide
def rowProgram := rangeProgram sweepBody rowSlots (4 : Fin 21)

def rowNext {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (x : Fin n) (cursor : Nat)
    (old : Option (Fin n × Fin n)) : Option (Fin n × Fin n) :=
  if hc : cursor < n then considerPair (Flow.eligible c f state) old (x,⟨cursor,hc⟩) else old

theorem row_rangeState {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (x : Fin n) (old : Option (Fin n × Fin n))
    (cursor : Nat) (hc : cursor≤n) :
    rangeState n (rowNext c f state x) cursor old=rowFound c f state x old cursor := by
  induction cursor with
  | zero => simp
  | succ k ih =>
    have hk : k < n := by omega
    rw [rangeState_step n k _ old hk,rowFound_succ c f state x old k hk,ih (by omega)]
    simp only [rowNext,dif_pos hk]

def RowPost {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (x : Fin n) (old : Option (Fin n × Fin n))
    (S : Nat) (reference : RegisterFile 20) (out : RegisterFile 20) : Prop :=
  StreamFrame (streamMutable sweepWrites rowSlots 4) out reference ∧ WordBound S out ∧
    sweepFound (rowFound c f state x old n) out ∧ out 4=List.replicate n true ∧ out 18=[] ∧ out 20=[]

/-- One actual row-major row scan, with a reusable saved bound and arbitrary
prior loop work. The graph arrays remain the original encoded arrays. -/
theorem runs_row {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (good : Flow.GoodSearch c f s state) (x : Fin n) (old : Option (Fin n × Fin n))
    (r : RegisterFile 20) (S : Nat) (size : WordBound S r) (big : 2*W≤S)
    (positive : 1≤S) (hnS : n≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f) (hstate : r 2=stateArray state)
    (hx : r 3=nodeWord x) (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true)
    (hfound : sweepFound old r) :
    rowProgram.Runs (450*(S+1)^2) r (RowPost c f state x old S r) := by
  have outside : ∀ j : Fin 21,j∈({0,1,2,3,5,17,19} : Finset (Fin 21)) →
      j∉streamMutable sweepWrites rowSlots 4 := by decide
  have codeUpdate : ∀ (old : Option (Fin n × Fin n)) r i word,(i=(4 : Fin 21) ∨ i=rowSlots 1 ∨ i=rowSlots 2) →
      sweepFound old r → sweepFound old (Function.update r i word) := by
    intro old r i word hi hold
    rcases hi with rfl | rfl | rfl
    all_goals exact (sweepFound_update old r _ word (by decide) (by decide) (by decide)).mpr hold
  have body : ∀ cursor : Nat,cursor < n → ∀ previous current,
      StreamFrame (streamMutable sweepWrites rowSlots 4) current r → WordBound S current →
      sweepFound previous current → current (rowSlots 0)=List.replicate n true →
      current 4=List.replicate cursor true → current (rowSlots 2)=[] →
      sweepBody.Runs (400*(S+1)) current (fun final =>
        StreamFrame sweepWrites final current ∧ WordBound S final ∧
          sweepFound (rowNext c f state x cursor previous) final) := by
    intro cursor hc previous current frame sz code hn' hy ht
    let y : Fin n := ⟨cursor,hc⟩
    have fixed (j : Fin 21) (hj : j∈({0,1,2,3,5,17,19} : Finset (Fin 21))) : current j=r j :=
      frame j (outside j hj)
    have cap : current 0=capacityArray c := (fixed 0 (by decide)).trans hcap
    have flow : current 1=flowArray W f := (fixed 1 (by decide)).trans hflow
    have paths : current 2=stateArray state := (fixed 2 (by decide)).trans hstate
    have source : current 3=nodeWord x := (fixed 3 (by decide)).trans hx
    have width : current 5=List.replicate W true := (fixed 5 (by decide)).trans hW
    have run := runs_sweepBody c f W capacityBound skew bound state x y current S sz big
      cap flow paths source hy width
    exact run.post (fun final he => by
      subst final
      refine ⟨?_,sweepResult_size c f W capacityBound skew bound state x y current S sz big positive cap flow paths width,?_⟩
      · exact fun j hj => sweepResult_frame c f W state x y current j hj
      · have found := sweepResult_found c f W capacityBound skew bound s state good x y previous current code source hy
        simpa only [rowNext,dif_pos hc,y,sweepFound] using found)
  have run := rangeFold_runs sweepBody rowSlots rowSlots_injective (4 : Fin 21)
    (by decide) (by decide) (by decide) sweepWrites
    (by decide) (by decide) (by decide) (by decide)
    n S (400*(S+1)) hnS (rowNext c f state x) old sweepFound codeUpdate r hn size hfound body
  have budget : S*(400*(S+1)+15)+16≤450*(S+1)^2 := by nlinarith
  apply (run.mono budget).post
  intro final hpost
  refine ⟨hpost.1,hpost.2.1,?_,hpost.2.2.2.1,hpost.2.2.2.2.1,hpost.2.2.2.2.2⟩
  have found := hpost.2.2.1
  rw [← rangeState_end n (rowNext c f state x) old,row_rangeState c f state x old n (by omega)] at found
  exact found

end QuartetApprox.MinCut.Word
