module
public import QuartetApprox.MinCutWordAugmentMatrixData
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentCounter
open WordProgram

def readSlots : Fin 8 → Fin 11 := ![0,1,2,4,5,3,6,7]
theorem readSlots_injective : Function.Injective readSlots := by decide
def readProgram := matrixProgram readSlots
def editProgram (up : Bool) := if up then WordPush.program (3 : Fin 11) true else WordDrop.program (3 : Fin 11)
def nextValue (up : Bool) (k : Nat) : Nat := if up then k+1 else k-1
def program (up : Bool) := sequence readProgram (sequence (editProgram up) AugmentMatrix.program)
def writes : Finset (Fin 11) := {0,3,4,5,6,7,8,9,10}
def readWrites : Finset (Fin 11) := {3,4,5,6,7}

theorem read_runs {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n)
    (r : RegisterFile 10) (S : Nat) (bound : WordBound S r)
    (matrix : r 0=matrixArray entry) (row : r 1=nodeWord x) (col : r 2=nodeWord y) :
    readProgram.Runs (67*(S+1)) r (fun final =>
      final 3=entry x y ∧ StreamFrame readWrites final r ∧ WordBound S final) := by
  let d := matrixReadAt entry x y
  have hm : r (readSlots 0)=encodeWords (d.rowBefore++encodeWords (d.colBefore++d.value::d.colAfter)::d.rowAfter) :=
    matrix.trans (matrixReadAt_code entry x y).symm
  have hx : r (readSlots 1)=List.replicate d.rowBefore.length true := by rw [matrixReadAt_row_index]; exact row
  have hy : r (readSlots 2)=List.replicate d.colBefore.length true := by rw [matrixReadAt_col_index]; exact col
  have he := eval_matrix_linear readSlots readSlots_injective d.rowBefore d.rowAfter d.colBefore d.colAfter d.value r S bound hm hx hy
  refine ⟨_,he,?_,?_,?_⟩
  · exact (matrix_value readSlots readSlots_injective d.rowAfter (encodeWords (d.colBefore++d.value::d.colAfter)) d.colAfter d.value r).trans (matrixReadAt_value entry x y)
  · intro j hj
    have hn : j≠3 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 := by
      simpa only [readWrites,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
    exact matrix_frame readSlots readSlots_injective _ _ _ _ _ j hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2
  · exact matrixRegisters_size readSlots readSlots_injective _ _ _ _ _ r S bound hm

theorem edit_eval (up : Bool) (k : Nat) (r : RegisterFile 10) (word : r 3=List.replicate k true) :
    (editProgram up).eval 2 ⟨(editProgram up).start,r⟩=
      some ⟨true,Function.update r 3 (List.replicate (nextValue up k) true)⟩ := by
  cases up
  · have h := WordDrop.eval_drop (3 : Fin 11) r
    simpa only [editProgram,Bool.false_eq_true,ite_false,WordDrop.program,word,nextValue,
      List.tail_replicate] using h
  · have h := WordPush.eval_push (3 : Fin 11) true r
    simpa only [editProgram,ite_true,WordPush.program,word,nextValue,List.replicate_succ] using h

/-- Read, change and replace one unary offset entry using the original
matrix serialization. Saved endpoint positions survive exactly. -/
theorem change_runs {n : Nat} (up : Bool) (entry : Fin n → Fin n → List Bool) (x y : Fin n)
    (k S : Nat) (r : RegisterFile 10) (bound : WordBound S r)
    (matrix : r 0=matrixArray entry) (row : r 1=nodeWord x) (col : r 2=nodeWord y)
    (entryWord : entry x y=List.replicate k true) (newBound : nextValue up k≤S)
    (newSize : (matrixArray (AugmentMatrix.replace entry x y (List.replicate (nextValue up k) true))).length≤S) :
    (program up).Runs (200*(S+1)) r (fun final =>
      final 0=matrixArray (AugmentMatrix.replace entry x y (List.replicate (nextValue up k) true)) ∧
      StreamFrame writes final r ∧ WordBound S final) := by
  obtain ⟨first,hfirst,hp⟩ := read_runs entry x y r S bound matrix row col
  let edited := Function.update first.registers (3 : Fin 11) (List.replicate (nextValue up k) true)
  have hword : first.registers 3=List.replicate k true := hp.1.trans entryWord
  have hedit := edit_eval up k first.registers hword
  have edited_bound : WordBound S edited := WordBound.update S _ hp.2.2 3 _ (by simpa using newBound)
  have hm : edited 0=matrixArray entry := by
    exact (Function.update_of_ne (by decide) _ _).trans ((hp.2.1 0 (by decide)).trans matrix)
  have hx : edited 1=nodeWord x := by
    exact (Function.update_of_ne (by decide) _ _).trans ((hp.2.1 1 (by decide)).trans row)
  have hy : edited 2=nodeWord y := by
    exact (Function.update_of_ne (by decide) _ _).trans ((hp.2.1 2 (by decide)).trans col)
  obtain ⟨last,hlast,hq⟩ := AugmentMatrix.runs_entry entry x y (List.replicate (nextValue up k) true)
    edited S edited_bound hm hx hy (Function.update_self _ _ _) newSize
  have hlast := sequence_eval (editProgram up) AugmentMatrix.program _ _ _ _ _ hedit hlast
  have hall := sequence_eval readProgram (sequence (editProgram up) AugmentMatrix.program) _ _ _ _ _ hfirst hlast
  have hr : (program up).Runs (67*(S+1)+(2+120*(S+1)+1)+1) r (fun final =>
      final 0=matrixArray (AugmentMatrix.replace entry x y (List.replicate (nextValue up k) true)) ∧
      StreamFrame writes final r ∧ WordBound S final) := by
    refine ⟨(last.mapState .second).mapState .second,?_,hq.1,?_,hq.2.2⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using hall
    · intro j hj
      have hh : j≠0 ∧ j≠3 ∧ j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 ∧ j≠9 ∧ j≠10 := by
        simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
      have hout : j∉AugmentMatrix.writes := by
        simp only [AugmentMatrix.writes,Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨hh.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2⟩
      exact (hq.2.1 j hout).trans ((Function.update_of_ne hh.2.1 _ _).trans (hp.2.1 j (by
        simp only [readWrites,Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩)))
  exact hr.mono (by omega)

theorem program_finite (up : Bool) : Finite (Control (program up)) := by
  cases up <;> infer_instance

end QuartetApprox.MinCut.Word.AugmentCounter
