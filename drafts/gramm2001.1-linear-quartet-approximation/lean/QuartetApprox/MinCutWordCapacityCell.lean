module
public import QuartetApprox.MinCutWordCapacityScalar
public import QuartetApprox.MinCutWordCapacityLookup
public import QuartetApprox.MinCutWordCapacityFold
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityCell
open WordProgram
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def xSlots : Fin 6 → Fin 27 := ![16,19,24,0,25,26]
def ySlots : Fin 6 → Fin 27 := ![16,20,24,1,25,26]
def scalarSlots : Fin 16 → Fin 27 := fun i => ⟨i.val,by omega⟩
def matrixSlots : Fin 11 → Fin 27 := ![18,19,20,3,4,5,6,7,8,9,10]
theorem xSlots_injective : Function.Injective xSlots := by decide
theorem ySlots_injective : Function.Injective ySlots := by decide
theorem scalarSlots_injective : Function.Injective scalarSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun i : Fin 27 => i.val) h)
theorem matrixSlots_injective : Function.Injective matrixSlots := by decide
def scalarProgram := CapacityScalar.program.mapRegisters scalarSlots
def matrixProgram := AugmentMatrix.program.mapRegisters matrixSlots
def program := sequence (arrayProgram xSlots)
  (sequence (arrayProgram ySlots) (sequence scalarProgram matrixProgram))

def saved : Finset (Fin 27) := {2,16,17,19,20,21,22,23}
def writes : Finset (Fin 27) := Finset.univ\saved
theorem matrixSlots_private (i : Fin 11) (hi : i∈AugmentMatrix.writes) : matrixSlots i∈writes := by
  fin_cases i
  all_goals first | decide | (simp [AugmentMatrix.writes] at hi)

theorem saved_large (j : Fin 27) (hj : j∉writes) (h2 : j≠2) : 16≤j.val := by
  fin_cases j <;> simp_all [writes,saved]

def Code {n : Nat} (W : Nat) (entry : Capacity.WordMatrix n) (r : RegisterFile 26) : Prop :=
  r 18=matrixArray entry ∧ ∀ u v,(entry u v).length≤W
def target (vs : List Nat) (qs : List (Request Nat)) : Capacity.WordMatrix vs.length :=
  fun x y => List.replicate (Capacity.capacity vs qs x y) true

theorem target_bound (vs : List Nat) (qs : List (Request Nat)) (W : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) : ∀ x y,(target vs qs x y).length≤W := by
  intro x y
  simpa only [target,List.length_replicate] using Capacity.capacity_bounded vs qs W weight x y

/-- One literal cell computation looks up the two original Nat labels,
scans the serialized requests, and performs the two actual array writes. -/
theorem program_runs (vs : List Nat) (qs : List (Request Nat)) (W S : Nat)
    (weight : 2*(qs.map Request.weight).sum≤W) (storage : storageBound vs.length W≤S)
    (x y : Fin vs.length) (entry : Capacity.WordMatrix vs.length) (r : RegisterFile 26)
    (small : WordBound S r) (vertices : r 16=Capacity.verticesWord vs)
    (requests : r 2=Capacity.requestsWord qs) (row : r 19=List.replicate x.val true)
    (col : r 20=List.replicate y.val true) (code : Code W entry r) :
    program.Runs (500*(S+1)^2) r (fun final => StreamFrame writes final r ∧ WordBound S final ∧
      Code W (AugmentMatrix.replace entry x y (target vs qs x y)) final) := by
  obtain ⟨first,hfirst,hp⟩ := Capacity.vertex_runs xSlots xSlots_injective vs x S r small vertices row
  have sourceY : first.registers 16=Capacity.verticesWord vs := (hp.2.1 16 (by decide) (by decide) (by decide) (by decide)).trans vertices
  have indexY : first.registers 20=List.replicate y.val true := (hp.2.1 20 (by decide) (by decide) (by decide) (by decide)).trans col
  obtain ⟨second,hsecond,hq⟩ := Capacity.vertex_runs ySlots ySlots_injective vs y S first.registers hp.2.2 sourceY indexY
  have aWord : second.registers 0=List.replicate vs[x] true := (hq.2.1 0 (by decide) (by decide) (by decide) (by decide)).trans hp.1
  have reqWord : second.registers 2=Capacity.requestsWord qs := (hq.2.1 2 (by decide) (by decide) (by decide) (by decide)).trans
    ((hp.2.1 2 (by decide) (by decide) (by decide) (by decide)).trans requests)
  have WS : W≤S := by have h := (storageBound_basics vs.length W).2.1.trans storage; omega
  obtain ⟨third,hthird,hs⟩ := CapacityScalar.program_runs_saved scalarSlots scalarSlots_injective qs S vs[x] vs[y]
    second.registers (fun i => hq.2.2 (scalarSlots i)) aWord hq.1 reqWord (weight.trans WS)
  have b3 := InitializeRepeat.framed_bound scalarSlots second.registers third.registers S hq.2.2 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2
  have outside (j : Fin 27) (hj : 16≤j.val) : ¬∃ i,scalarSlots i=j := by
    rintro ⟨i,he⟩
    have hv := congrArg (fun k : Fin 27 => k.val) he
    dsimp [scalarSlots] at hv
    omega
  have matrix : third.registers 18=matrixArray entry := (hs.2.2.2.2.2.2 18 (outside 18 (by decide))).trans
    ((hq.2.1 18 (by decide) (by decide) (by decide) (by decide)).trans
      ((hp.2.1 18 (by decide) (by decide) (by decide) (by decide)).trans code.1))
  have row' : third.registers 19=List.replicate x.val true := (hs.2.2.2.2.2.2 19 (outside 19 (by decide))).trans
    ((hq.2.1 19 (by decide) (by decide) (by decide) (by decide)).trans
      ((hp.2.1 19 (by decide) (by decide) (by decide) (by decide)).trans row))
  have col' : third.registers 20=List.replicate y.val true := (hs.2.2.2.2.2.2 20 (outside 20 (by decide))).trans
    ((hq.2.1 20 (by decide) (by decide) (by decide) (by decide)).trans
      ((hp.2.1 20 (by decide) (by decide) (by decide) (by decide)).trans col))
  have newBound := AugmentEdge.replace_bound entry W code.2 x y _ (target_bound vs qs W weight x y)
  have newSize : (matrixArray (AugmentMatrix.replace entry x y (target vs qs x y))).length≤S :=
    AugmentEdge.matrixArray_bound _ W S (by intro u v; exact (newBound u v).trans (by omega)) storage
  obtain ⟨last,hlast,hm⟩ := AugmentMatrix.runs_entry_saved matrixSlots matrixSlots_injective entry x y
    (target vs qs x y) third.registers S (fun i => b3 (matrixSlots i)) matrix row' col' hs.2.2.2.1 newSize
  have b4 := InitializeRepeat.framed_bound matrixSlots third.registers last.registers S b3 hm.2.2
    (by intro j hj; exact hm.2.1 j (fun ⟨i,hi,he⟩ => hj ⟨i,he⟩))
  have hlast := sequence_eval scalarProgram matrixProgram _ _ _ _ _ hthird hlast
  have hmiddle := sequence_eval (arrayProgram ySlots) (sequence scalarProgram matrixProgram) _ _ _ _ _ hsecond hlast
  have hall := sequence_eval (arrayProgram xSlots) _ _ _ _ _ _ hfirst hmiddle
  have hr : program.Runs (33*(S+1)+(33*(S+1)+(300*(S+1)^2+120*(S+1)+1)+1)+1) r
      (fun final => StreamFrame writes final r ∧ WordBound S final ∧
        Code W (AugmentMatrix.replace entry x y (target vs qs x y)) final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second (SequenceState.second q))),?_,?_,b4,hm.1,newBound⟩
    · simpa only [program,scalarProgram,matrixProgram,WordProgram.sequence,WordConfig.mapState] using hall
    · intro j hj
      have ne (k : Fin 27) (hk : k∈writes) : j≠k := fun h => hj (h.symm ▸ hk)
      have matrixOutside : ¬∃ i∈AugmentMatrix.writes,matrixSlots i=j := by
        rintro ⟨i,hi,he⟩
        have hm : matrixSlots i∈writes := matrixSlots_private i hi
        exact hj (he ▸ hm)
      have scalarFrame : third.registers j=second.registers j := by
        by_cases h2 : j=2
        · subst j; exact hs.2.2.1
        · have large : 16≤j.val := saved_large j hj h2
          exact hs.2.2.2.2.2.2 j (outside j large)
      exact (hm.2.1 j matrixOutside).trans (scalarFrame.trans
        ((hq.2.1 j (ne 24 (by decide)) (ne 1 (by decide)) (ne 25 (by decide)) (ne 26 (by decide))).trans
          (hp.2.1 j (ne 24 (by decide)) (ne 0 (by decide)) (ne 25 (by decide)) (ne 26 (by decide)))))
  exact hr.mono (by nlinarith)

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control CapacityScalar.program) := CapacityScalar.program_finite
  letI : Fintype (Control CapacityScalar.program) := Fintype.ofFinite _
  change Finite (SequenceState (Control (arrayProgram xSlots))
    (SequenceState (Control (arrayProgram ySlots))
      (SequenceState (Control CapacityScalar.program) (Control AugmentMatrix.program))))
  infer_instance

end QuartetApprox.MinCut.Word.CapacityCell
