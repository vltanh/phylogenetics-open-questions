module
public import QuartetApprox.MinCutWordSweepBody
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def sweepWrites : Finset (Fin 21) := Finset.univ.filter (fun j => 6≤j.val ∧ j.val<17)
def sweepFound {n : Nat} (found : Option (Fin n × Fin n)) (r : RegisterFile 20) : Prop :=
  FoundCode found (sweepLocal r)

theorem sweepFound_update {n : Nat} (found : Option (Fin n × Fin n))
    (r : RegisterFile 20) (i : Fin 21) (word : List Bool)
    (h14 : i≠14) (h15 : i≠15) (h16 : i≠16) :
    sweepFound found (Function.update r i word) ↔ sweepFound found r := by
  cases found with
  | none => simp [sweepFound,FoundCode,sweepLocal,sweepSlots,Ne.symm h14]
  | some e =>
    obtain ⟨x,y⟩ := e
    simp [sweepFound,FoundCode,sweepLocal,sweepSlots,Ne.symm h14,Ne.symm h15,Ne.symm h16]

theorem sweepResult_frame {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (W : Nat) (state : Flow.SearchState (Fin n))
    (x y : Fin n) (r : RegisterFile 20) (j : Fin 21) (outside : j∉sweepWrites) :
    sweepResult c f W state x y r j=r j := by
  have hout : ¬(6≤j.val ∧ j.val<17) := by simpa [sweepWrites] using outside
  by_cases hj : j.val<6
  · let i : Fin 6 := ⟨j.val,hj⟩
    have hi : Fin.castLE (by decide : 6≤21) i=j := Fin.ext rfl
    rw [← hi]
    exact sweepResult_sources c f W state x y r i
  · exact sweepResult_high c f W state x y r j (by omega)

def rowFound {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (x : Fin n) (old : Option (Fin n × Fin n))
    (cursor : Nat) : Option (Fin n × Fin n) :=
  (((List.finRange n).take cursor).map (fun y => (x,y))).foldl
    (considerPair (Flow.eligible c f state)) old

@[simp] theorem rowFound_zero {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n))
    (x : Fin n) (old : Option (Fin n × Fin n)) : rowFound c f state x old 0=old := by
  simp [rowFound]

theorem rowFound_succ {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n))
    (x : Fin n) (old : Option (Fin n × Fin n)) (cursor : Nat) (hc : cursor<n) :
    rowFound c f state x old (cursor+1)=
      considerPair (Flow.eligible c f state) (rowFound c f state x old cursor) (x,⟨cursor,hc⟩) := by
  have ht := List.take_succ_eq_append_getElem (l := List.finRange n) (i := cursor) (by simpa using hc)
  unfold rowFound
  rw [ht,List.map_append,List.foldl_append]
  simp

def rowsFound {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (state : Flow.SearchState (Fin n)) (old : Option (Fin n × Fin n))
    (cursor : Nat) : Option (Fin n × Fin n) :=
  ((List.finRange n).take cursor).foldl (fun previous x => rowFound c f state x previous n) old

@[simp] theorem rowsFound_zero {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n))
    (old : Option (Fin n × Fin n)) : rowsFound c f state old 0=old := by
  simp [rowsFound]

theorem rowsFound_succ {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n))
    (old : Option (Fin n × Fin n)) (cursor : Nat) (hc : cursor<n) :
    rowsFound c f state old (cursor+1)=
      rowFound c f state ⟨cursor,hc⟩ (rowsFound c f state old cursor) n := by
  have ht := List.take_succ_eq_append_getElem (l := List.finRange n) (i := cursor) (by simpa using hc)
  unfold rowsFound
  rw [ht,List.foldl_append]
  simp

theorem rowsFound_end {n : Nat} (c : Flow.Capacity (Fin n))
    (f : Flow.Assignment (Fin n)) (state : Flow.SearchState (Fin n)) :
    rowsFound c f state none n=Flow.nextEdge (List.finRange n) c f state := by
  unfold rowsFound rowFound
  have ht : (List.finRange n).take n=List.finRange n := List.take_of_length_le (by simp)
  simp only [ht]
  rw [← List.foldl_flatMap]
  exact considerPair_row_major c f state

end QuartetApprox.MinCut.Word
