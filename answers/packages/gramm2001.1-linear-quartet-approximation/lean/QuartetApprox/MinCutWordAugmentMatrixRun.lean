module
public import QuartetApprox.MinCutWordAugmentMatrix
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentMatrix
open WordProgram

theorem fetched_saved (rowAfter : List (List Bool)) (oldRow : List Bool) (r : RegisterFile 10)
    (j : Fin 11) (hj : j.val<4) : fetched rowAfter oldRow r j=r j := by
  exact array_frame readRow readRow_injective _ _ _ j (by simp [readRow]; omega)
    (by simp [readRow]; omega) (by simp [readRow]; omega) (by simp [readRow]; omega)

theorem inner_saved (rowAfter colBefore colAfter : List (List Bool))
    (oldRow new : List Bool) (r : RegisterFile 10) (j : Fin 11) (hj : j.val<4) :
    innerWritten rowAfter colBefore colAfter oldRow new r j=r j := by
  unfold innerWritten
  rw [writtenAt_frame writeRow _ _ _ _ j (by
    rintro ⟨i,hi⟩
    have he := congrArg (fun j : Fin 11 => j.val) hi
    fin_cases i <;> simp [writeRow] at he <;> omega)]
  simp only [cleared,newCopied,colCopied,Function.update_of_ne (show j≠7 by
    intro h; subst j; simp at hj)]
  rw [copyRegisters_frame copyNew _ j (by simp [copyNew]; omega) (by simp [copyNew]; omega),
    copyRegisters_frame copyCol _ j (by simp [copyCol]; omega) (by simp [copyCol]; omega)]
  exact fetched_saved _ _ _ j hj

def copyClock (slot : Fin 3 → Fin 11) (r : RegisterFile 10) : Nat :=
  (r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10

theorem copyClock_bound (slot : Fin 3 → Fin 11) (r : RegisterFile 10) (S : Nat)
    (size : WordBound S r) : copyClock slot r≤9*S+10 := by
  have h0 := size (slot 0)
  have h1 := size (slot 1)
  have h2 := size (slot 2)
  dsimp only [copyClock]
  omega

/-- Exact normalized matrix replacement, with a linear word-step bound in
the maximum stored word size. Both array writes execute their actual
push/pop code, and saved indices/new value survive. -/
theorem runs_matrix (rowBefore rowAfter colBefore colAfter : List (List Bool))
    (old new : List Bool) (r : RegisterFile 10) (S : Nat) (bound : WordBound S r)
    (matrix : r 0=encodeWords (rowBefore++encodeWords (colBefore++old::colAfter)::rowAfter))
    (row : r 1=List.replicate rowBefore.length true)
    (col : r 2=List.replicate colBefore.length true) (value : r 3=new)
    (newSize : (encodeWords (rowBefore++encodeWords (colBefore++new::colAfter)::rowAfter)).length≤S) :
    program.Runs (120*(S+1)) r (fun final =>
      final=output rowBefore rowAfter colBefore colAfter (encodeWords (colBefore++old::colAfter)) new r ∧
      WordBound S final) := by
  let oldRow := encodeWords (colBefore++old::colAfter)
  let newRow := encodeWords (colBefore++new::colAfter)
  let r1 := fetched rowAfter oldRow r
  let r2 := colCopied rowAfter oldRow r
  let r3 := newCopied rowAfter oldRow r
  let r4 := cleared rowAfter oldRow r
  let r5 := innerWritten rowAfter colBefore colAfter oldRow new r
  let r6 := rowCopied rowAfter colBefore colAfter oldRow new r
  let r7 := output rowBefore rowAfter colBefore colAfter oldRow new r
  obtain ⟨b1,b2,b3,b4,b5,b6,b7⟩ := stage_bounds rowBefore rowAfter colBefore colAfter old new r S bound matrix newSize
  have h1 := eval_array_linear readRow readRow_injective rowBefore rowAfter oldRow r S bound matrix row
  have h2 := copyProgram_eval copyCol copyCol_injective r1
  have h3 := copyProgram_eval copyNew copyNew_injective r2
  have h4 := eval_clearProgram (7 : Fin 11) r3
  have r4row : r4 4=oldRow := by
    simp only [r4,cleared,newCopied,colCopied]
    rw [Function.update_of_ne (by decide : (4 : Fin 11)≠7),
      copyRegisters_frame copyNew _ 4 (by decide) (by decide),
      copyRegisters_frame copyCol _ 4 (by decide) (by decide)]
    exact array_value readRow readRow_injective _ _ _
  have r4col : r4 5=List.replicate colBefore.length true := by
    simp only [r4,cleared,newCopied]
    rw [Function.update_of_ne (by decide : (5 : Fin 11)≠7),
      copyRegisters_frame copyNew _ 5 (by decide) (by decide)]
    exact (copyRegisters_target copyCol _).trans ((fetched_saved _ _ _ 2 (by decide)).trans col)
  have r4new : r4 6=new := by
    simp only [r4,cleared,Function.update_of_ne (by decide : (6 : Fin 11)≠7)]
    exact (copyRegisters_target copyNew _).trans
      ((copyRegisters_frame copyCol _ 3 (by decide) (by decide)).trans
        ((fetched_saved _ _ _ 3 (by decide)).trans value))
  have r4clear : r4 7=[] := Function.update_self _ _ _
  have h5 := eval_writeAt writeRow writeRow_injective colBefore colAfter old new r4 r4row r4col r4new r4clear
  have r6matrix : r6 0=encodeWords (rowBefore++oldRow::rowAfter) := by
    exact (copyRegisters_frame copyRow _ 0 (by decide) (by decide)).trans
      ((inner_saved _ _ _ _ _ _ 0 (by decide)).trans matrix)
  have r6row : r6 5=List.replicate rowBefore.length true := by
    exact (copyRegisters_target copyRow _).trans ((inner_saved _ _ _ _ _ _ 1 (by decide)).trans row)
  have r6value : r6 4=newRow := by
    exact (copyRegisters_frame copyRow _ 4 (by decide) (by decide)).trans
      (writtenAt_value writeRow writeRow_injective _ _ _ _)
  have r6clear : r6 7=[] := by
    exact (copyRegisters_frame copyRow _ 7 (by decide) (by decide)).trans
      (writtenAt_clear writeRow writeRow_injective _ _ _ _ 3 (by decide))
  have h6 := copyProgram_eval copyRow copyRow_injective r5
  have h7 := eval_writeAt writeMatrix writeMatrix_injective rowBefore rowAfter oldRow newRow r6
    r6matrix r6row r6value r6clear
  have h67 := sequence_eval (copyProgram copyRow) (writeAtProgram writeMatrix) _ _ _ _ _ h6 h7
  have h567 := sequence_eval (writeAtProgram writeRow) _ _ _ _ _ _ h5 h67
  have h4567 := sequence_eval (clearProgram (7 : Fin 11)) _ _ _ _ _ _ h4 h567
  have h34567 := sequence_eval (copyProgram copyNew) _ _ _ _ _ _ h3 h4567
  have h234567 := sequence_eval (copyProgram copyCol) _ _ _ _ _ _ h2 h34567
  have hall := sequence_eval (arrayProgram readRow) _ _ _ _ _ _ h1 h234567
  let budget := 33*(S+1)+copyClock copyCol r1+copyClock copyNew r2+(r3 7).length+2+
    10*(oldRow.length+new.length+1)+copyClock copyRow r5+
      10*((encodeWords (rowBefore++oldRow::rowAfter)).length+newRow.length+1)+6
  have hr : program.Runs budget r (fun final => final=r7 ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second (.second (.second (.second .halt))))),r7⟩,?_,rfl,b7⟩
    convert hall using 1
    · simp only [program,WordConfig.mapState,WordProgram.sequence]
      congr 1
      dsimp only [budget,copyClock,oldRow]
      omega
    · simp only [WordConfig.mapState,r7,output,r6,newRow]
  apply hr.mono
  have hc1 := copyClock_bound copyCol r1 S b1
  have hc2 := copyClock_bound copyNew r2 S b2
  have hc3 := copyClock_bound copyRow r5 S b5
  have hold : oldRow.length≤S := by simpa only [← r4row] using b4 4
  have hnew : new.length≤S := by simpa only [← value] using bound 3
  have hmatrix : (encodeWords (rowBefore++oldRow::rowAfter)).length≤S := by
    have h := bound 0
    rw [matrix] at h
    exact h
  have hnewRow : newRow.length≤S := by simpa only [← r6value] using b6 4
  have hclear : (r3 7).length≤S := by simpa only [r3,oldRow] using b3 7
  dsimp only [budget]
  omega

end QuartetApprox.MinCut.Word.AugmentMatrix
