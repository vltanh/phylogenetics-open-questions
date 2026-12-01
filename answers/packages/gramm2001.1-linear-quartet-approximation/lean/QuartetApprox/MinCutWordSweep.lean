module
public import QuartetApprox.MinCutWordSweepRow
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def rowsSlots : Fin 3 → Fin 21 := ![17,19,20]
theorem rowsSlots_injective : Function.Injective rowsSlots := by decide
def rowWrites : Finset (Fin 21) := insert 4 (insert 18 sweepWrites)
def sweepProgram := rangeProgram rowProgram rowsSlots (3 : Fin 21)

def rowsNext {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (cursor : Nat)
    (old : Option (Fin n × Fin n)) : Option (Fin n × Fin n) :=
  if hc : cursor < n then rowFound c f state ⟨cursor,hc⟩ old n else old

theorem rows_rangeState {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (old : Option (Fin n × Fin n))
    (cursor : Nat) (hc : cursor≤n) :
    rangeState n (rowsNext c f state) cursor old=rowsFound c f state old cursor := by
  induction cursor with
  | zero => simp
  | succ k ih =>
    have hk : k < n := by omega
    rw [rangeState_step n k _ old hk,rowsFound_succ c f state old k hk,ih (by omega)]
    simp only [rowsNext,dif_pos hk]

theorem RowPost.frame_temp {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (x : Fin n) (old : Option (Fin n × Fin n))
    (S : Nat) (reference out : RegisterFile 20) (post : RowPost c f state x old S reference out)
    (empty : reference 20=[]) : StreamFrame rowWrites out reference := by
  intro j hj
  by_cases ht : j=20
  · subst j
    exact post.2.2.2.2.2.trans empty.symm
  · apply post.1 j
    exact (by decide : ∀ j : Fin 21,j∉rowWrites → j≠20 →
      j∉streamMutable sweepWrites rowSlots 4) j hj ht

def SweepPost {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (S : Nat) (reference out : RegisterFile 20) : Prop :=
  StreamFrame (streamMutable rowWrites rowsSlots 3) out reference ∧ WordBound S out ∧
    sweepFound (Flow.nextEdge (List.finRange n) c f state) out ∧
      out 3=List.replicate n true ∧ out 19=[] ∧ out 20=[]

/-- Two literal finite range loops return the first actual residual edge,
in exactly the row-major order of the original `Flow.nextEdge` definition. -/
theorem runs_sweep {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (good : Flow.GoodSearch c f s state) (r : RegisterFile 20) (S : Nat)
    (size : WordBound S r) (big : 2*W≤S) (positive : 1≤S) (hnS : n≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f) (hstate : r 2=stateArray state)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true) (hfound : r 14=[]) :
    sweepProgram.Runs (500*(S+1)^3) r (SweepPost c f state S r) := by
  have outside : ∀ j : Fin 21,j∈({0,1,2,5,17} : Finset (Fin 21)) →
      j∉streamMutable rowWrites rowsSlots 3 := by decide
  have codeUpdate : ∀ (old : Option (Fin n × Fin n)) r i word,
      (i=(3 : Fin 21) ∨ i=rowsSlots 1 ∨ i=rowsSlots 2) →
      sweepFound old r → sweepFound old (Function.update r i word) := by
    intro old r i word hi hold
    rcases hi with rfl | rfl | rfl
    all_goals exact (sweepFound_update old r _ word (by decide) (by decide) (by decide)).mpr hold
  have body : ∀ cursor : Nat,cursor < n → ∀ previous current,
      StreamFrame (streamMutable rowWrites rowsSlots 3) current r → WordBound S current →
      sweepFound previous current → current (rowsSlots 0)=List.replicate n true →
      current 3=List.replicate cursor true → current (rowsSlots 2)=[] →
      rowProgram.Runs (450*(S+1)^2) current (fun final =>
        StreamFrame rowWrites final current ∧ WordBound S final ∧
          sweepFound (rowsNext c f state cursor previous) final) := by
    intro cursor hc previous current frame sz code hn' hx ht
    let x : Fin n := ⟨cursor,hc⟩
    have fixed (j : Fin 21) (hj : j∈({0,1,2,5,17} : Finset (Fin 21))) : current j=r j :=
      frame j (outside j hj)
    have cap : current 0=capacityArray c := (fixed 0 (by decide)).trans hcap
    have flow : current 1=flowArray W f := (fixed 1 (by decide)).trans hflow
    have paths : current 2=stateArray state := (fixed 2 (by decide)).trans hstate
    have width : current 5=List.replicate W true := (fixed 5 (by decide)).trans hW
    have run := runs_row c f W capacityBound skew bound s state good x previous current S
      sz big positive hnS cap flow paths hx width hn' code
    exact run.post (fun final post => by
      refine ⟨RowPost.frame_temp c f state x previous S current final post ht,post.2.1,?_⟩
      simpa only [rowsNext,dif_pos hc,x] using post.2.2.1)
  have code : sweepFound (none : Option (Fin n × Fin n)) r := hfound
  have run := rangeFold_runs rowProgram rowsSlots rowsSlots_injective (3 : Fin 21)
    (by decide) (by decide) (by decide) rowWrites
    (by decide) (by decide) (by decide) (by decide)
    n S (450*(S+1)^2) hnS (rowsNext c f state) none sweepFound codeUpdate r hn size code body
  have budget : S*(450*(S+1)^2+15)+16≤500*(S+1)^3 := by nlinarith
  apply (run.mono budget).post
  intro final hpost
  refine ⟨hpost.1,hpost.2.1,?_,hpost.2.2.2.1,hpost.2.2.2.2.1,hpost.2.2.2.2.2⟩
  have found := hpost.2.2.1
  rw [← rangeState_end n (rowsNext c f state) none,
    rows_rangeState c f state none n (by omega),rowsFound_end] at found
  exact found

end QuartetApprox.MinCut.Word
