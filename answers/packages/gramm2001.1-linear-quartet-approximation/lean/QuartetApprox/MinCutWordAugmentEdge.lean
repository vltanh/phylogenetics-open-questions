module
public import QuartetApprox.MinCutWordAugmentEdgeData
public import QuartetApprox.MinCutWordAugmentCounterFrame
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentEdge
open WordProgram

def reverseSlots : Fin 11 → Fin 11 := ![0,2,1,3,4,5,6,7,8,9,10]
theorem reverseSlots_injective : Function.Injective reverseSlots := by decide
theorem reverseSlots_involutive (i : Fin 11) : reverseSlots (reverseSlots i)=i := by fin_cases i <;> rfl
def reverseProgram := (AugmentCounter.program false).mapRegisters reverseSlots

/-- A unit residual-edge augmentation makes two literal matrix changes:
increment the forward offset and decrement the reverse offset. -/
def program := sequence (AugmentCounter.program true) reverseProgram
def writes : Finset (Fin 11) := AugmentCounter.writes

theorem edge_runs {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (x y : Fin n) (hne : x≠y) (positive : 0<Flow.residual c f x y)
    (storage : storageBound n W≤S) (r : RegisterFile 10) (small : WordBound S r)
    (matrix : r 0=flowArray W f) (row : r 1=nodeWord x) (col : r 2=nodeWord y) :
    program.Runs (500*(S+1)) r (fun final =>
      final 0=flowArray W (Flow.edgeUpdate f x y) ∧ StreamFrame writes final r ∧ WordBound S final) := by
  have forward := forward_size c f W S capBound skew bound x y hne positive storage
  have reverse := reverse_size c f W S capBound skew bound x y hne positive storage
  obtain ⟨first,hfirst,hp⟩ := AugmentCounter.change_runs true (entry W f) x y (Flow.encodedFlow W f x y) S r small
    matrix row col rfl forward.1 forward.2
  have hrow : first.registers 2=nodeWord y := (hp.2.1 2 (by decide)).trans col
  have hcol : first.registers 1=nodeWord x := (hp.2.1 1 (by decide)).trans row
  have newSize : (matrixArray (AugmentMatrix.replace (forwardEntry W f x y) y x
      (List.replicate (Flow.encodedFlow W f y x-1) true))).length≤S := by
    rw [reverse.2]
    exact matrixArray_bound _ W S (by
      intro u v
      simpa only [entry,List.length_replicate] using
        (Flow.flow_encoding c (Flow.edgeUpdate f x y) W capBound (Flow.edgeUpdate_skew f x y skew)
          (Flow.edgeUpdate_bound c f x y hne bound positive) u v).2.1) storage
  obtain ⟨last,hlast,hq⟩ := AugmentCounter.change_runs_saved false reverseSlots reverseSlots_injective
    (forwardEntry W f x y) y x (Flow.encodedFlow W f y x) S first.registers
    (fun i => hp.2.2 (reverseSlots i)) hp.1 hrow hcol (forward_reverse_value W f x y hne)
    reverse.1 newSize
  have hall := sequence_eval (AugmentCounter.program true) reverseProgram _ _ _ _ _ hfirst hlast
  have hr : program.Runs (200*(S+1)+200*(S+1)+1) r (fun final =>
      final 0=flowArray W (Flow.edgeUpdate f x y) ∧ StreamFrame writes final r ∧ WordBound S final) := by
    refine ⟨last.mapState .second,?_,?_,?_,?_⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using hall
    · have h := hq.1
      rw [show AugmentCounter.nextValue false (Flow.encodedFlow W f y x)=Flow.encodedFlow W f y x-1 from rfl,
        reverse.2] at h
      exact h
    · intro j hj
      have hout : ¬∃ i∈AugmentCounter.writes,reverseSlots i=j := by
        rintro ⟨i,hi,hij⟩
        have hmem : reverseSlots i∈writes := by
          fin_cases i <;> simpa [AugmentCounter.writes,writes,reverseSlots] using hi
        exact hj (hij ▸ hmem)
      exact (hq.2.1 j hout).trans (hp.2.1 j hj)
    · intro j
      have h := hq.2.2 (reverseSlots j)
      simpa only [reverseSlots_involutive,WordConfig.mapState] using h
  exact hr.mono (by omega)

theorem edge_runs_saved {K n : Nat} (slot : Fin 11 → Fin (K+1)) (hi : Function.Injective slot)
    (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n)) (W S : Nat)
    (capBound : ∀ u v,c u v≤W) (skew : ∀ u v,f u v= -f v u) (bound : ∀ u v,f u v≤(c u v : Int))
    (x y : Fin n) (hne : x≠y) (positive : 0<Flow.residual c f x y) (storage : storageBound n W≤S)
    (r : RegisterFile K) (small : ∀ i : Fin 11,(r (slot i)).length≤S)
    (matrix : r (slot 0)=flowArray W f) (row : r (slot 1)=nodeWord x) (col : r (slot 2)=nodeWord y) :
    (program.mapRegisters slot).Runs (500*(S+1)) r (fun final =>
      final (slot 0)=flowArray W (Flow.edgeUpdate f x y) ∧
      (∀ j : Fin (K+1),(¬∃ i∈writes,slot i=j) → final j=r j) ∧
      ∀ i : Fin 11,(final (slot i)).length≤S) := by
  let localFile : RegisterFile 10 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := edge_runs c f W S capBound skew bound x y hne positive storage localFile small matrix row col
  have hp := eval_mapRegisters program slot hi r (500*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · intro j hj
    by_cases inside : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := inside
      have hout : i∉writes := fun hin => hj ⟨i,hin,rfl⟩
      simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1 i hout
    · exact Function.extend_apply' final.registers r j inside
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2 i

theorem program_finite : Finite (Control program) := by
  letI : Finite (Control (AugmentCounter.program true)) := AugmentCounter.program_finite true
  letI : Finite (Control (AugmentCounter.program false)) := AugmentCounter.program_finite false
  letI : Fintype (Control (AugmentCounter.program true)) := Fintype.ofFinite _
  letI : Fintype (Control (AugmentCounter.program false)) := Fintype.ofFinite _
  change Finite (SequenceState (Control (AugmentCounter.program true)) (Control (AugmentCounter.program false)))
  infer_instance

end QuartetApprox.MinCut.Word.AugmentEdge
