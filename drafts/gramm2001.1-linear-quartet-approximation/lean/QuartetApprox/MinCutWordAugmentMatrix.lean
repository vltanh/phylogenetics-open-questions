module
public import QuartetApprox.MinCutWordWrite
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentMatrix
open WordProgram

def readRow : Fin 6 → Fin 11 := ![0,1,8,4,9,10]
def copyCol : Fin 3 → Fin 11 := ![2,5,10]
def copyNew : Fin 3 → Fin 11 := ![3,6,10]
def writeRow : Fin 4 → Fin 11 := ![4,5,6,7]
def copyRow : Fin 3 → Fin 11 := ![1,5,10]
def writeMatrix : Fin 4 → Fin 11 := ![0,5,4,7]
theorem readRow_injective : Function.Injective readRow := by decide
theorem copyCol_injective : Function.Injective copyCol := by decide
theorem copyNew_injective : Function.Injective copyNew := by decide
theorem writeRow_injective : Function.Injective writeRow := by decide
theorem copyRow_injective : Function.Injective copyRow := by decide
theorem writeMatrix_injective : Function.Injective writeMatrix := by decide

/-- Replace one encoded matrix entry by two literal bounded-array writes.
The matrix is register0, saved row/column positions1/2, and saved new word3.
All other words are ordinary push/pop work registers. -/
def program := sequence (arrayProgram readRow)
  (sequence (copyProgram copyCol)
    (sequence (copyProgram copyNew)
      (sequence (clearProgram (7 : Fin 11))
        (sequence (writeAtProgram writeRow)
          (sequence (copyProgram copyRow) (writeAtProgram writeMatrix))))))

noncomputable def fetched (rowAfter : List (List Bool)) (oldRow : List Bool) (r : RegisterFile 10) :=
  arrayRegisters readRow rowAfter oldRow r
noncomputable def colCopied (rowAfter : List (List Bool)) (oldRow : List Bool) (r : RegisterFile 10) :=
  copyRegisters copyCol (fetched rowAfter oldRow r)
noncomputable def newCopied (rowAfter : List (List Bool)) (oldRow : List Bool) (r : RegisterFile 10) :=
  copyRegisters copyNew (colCopied rowAfter oldRow r)
noncomputable def cleared (rowAfter : List (List Bool)) (oldRow : List Bool) (r : RegisterFile 10) :=
  Function.update (newCopied rowAfter oldRow r) 7 []
noncomputable def innerWritten (rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) :=
  writtenAt writeRow colBefore colAfter new (cleared rowAfter oldRow r)
noncomputable def rowCopied (rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) :=
  copyRegisters copyRow (innerWritten rowAfter colBefore colAfter oldRow new r)
noncomputable def output (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) :=
  writtenAt writeMatrix rowBefore rowAfter (encodeWords (colBefore++new::colAfter))
    (rowCopied rowAfter colBefore colAfter oldRow new r)

def writes : Finset (Fin 11) := {0,4,5,6,7,8,9,10}

theorem output_value (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) :
    output rowBefore rowAfter colBefore colAfter oldRow new r 0=
      encodeWords (rowBefore++encodeWords (colBefore++new::colAfter)::rowAfter) :=
  writtenAt_value writeMatrix writeMatrix_injective _ _ _ _

theorem output_frame (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) :
    StreamFrame writes (output rowBefore rowAfter colBefore colAfter oldRow new r) r := by
  intro j hj
  have hh : j≠0 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 ∧ j≠9 ∧ j≠10 := by
    simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
  unfold output rowCopied innerWritten cleared newCopied colCopied fetched
  rw [writtenAt_frame writeMatrix _ _ _ _ j (by
    rintro ⟨i,hi⟩
    fin_cases i <;> simp_all [writeMatrix])]
  rw [copyRegisters_frame copyRow _ j hh.2.2.1 hh.2.2.2.2.2.2.2]
  rw [writtenAt_frame writeRow _ _ _ _ j (by
    rintro ⟨i,hi⟩
    fin_cases i <;> simp_all [writeRow])]
  rw [Function.update_of_ne hh.2.2.2.2.1]
  rw [copyRegisters_frame copyNew _ j hh.2.2.2.1 hh.2.2.2.2.2.2.2]
  rw [copyRegisters_frame copyCol _ j hh.2.2.1 hh.2.2.2.2.2.2.2]
  exact array_frame readRow readRow_injective _ _ _ j hh.2.2.2.2.2.1 hh.2.1
    hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2

theorem copy_bound {K : Nat} (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) (S : Nat)
    (bound : WordBound S r) : WordBound S (copyRegisters slot r) := by
  exact (bound.update _ _ _ [] (by simp)).update _ _ _ (r (slot 0)) (bound (slot 0))

theorem written_bound {K : Nat} (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (new : List Bool) (r : RegisterFile K) (S : Nat)
    (bound : WordBound S r) (size : (encodeWords (before++new::after)).length≤S) :
    WordBound S (writtenAt slot before after new r) := by
  intro j
  by_cases inside : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := inside
    by_cases hi0 : i=0
    · subst i
      simpa only [writtenAt_value slot hi] using size
    · rw [writtenAt_clear slot hi _ _ _ _ i hi0]
      simp
  · rw [writtenAt_frame slot _ _ _ _ j inside]
    exact bound j

theorem stage_bounds (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (old new : List Bool) (r : RegisterFile 10) (S : Nat) (bound : WordBound S r)
    (matrix : r 0=encodeWords (rowBefore++encodeWords (colBefore++old::colAfter)::rowAfter))
    (newSize : (encodeWords (rowBefore++encodeWords (colBefore++new::colAfter)::rowAfter)).length≤S) :
    let oldRow := encodeWords (colBefore++old::colAfter)
    WordBound S (fetched rowAfter oldRow r) ∧ WordBound S (colCopied rowAfter oldRow r) ∧
      WordBound S (newCopied rowAfter oldRow r) ∧ WordBound S (cleared rowAfter oldRow r) ∧
      WordBound S (innerWritten rowAfter colBefore colAfter oldRow new r) ∧
      WordBound S (rowCopied rowAfter colBefore colAfter oldRow new r) ∧
      WordBound S (output rowBefore rowAfter colBefore colAfter oldRow new r) := by
  dsimp only
  have rowSize : (encodeWords (colBefore++new::colAfter)).length≤S := by
    simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at newSize ⊢
    omega
  have hf := arrayRegisters_size readRow readRow_injective rowBefore rowAfter
    (encodeWords (colBefore++old::colAfter)) r S bound matrix
  have hc := copy_bound copyCol _ S hf
  have hn := copy_bound copyNew _ S hc
  have hz := WordBound.update S _ hn 7 [] (by simp)
  have hi := written_bound writeRow writeRow_injective colBefore colAfter new _ S hz rowSize
  have hr := copy_bound copyRow _ S hi
  have ho := written_bound writeMatrix writeMatrix_injective rowBefore rowAfter _ _ S hr newSize
  exact ⟨hf,hc,hn,hz,hi,hr,ho⟩

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.AugmentMatrix
