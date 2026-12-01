module
public import QuartetApprox.MinCutWordEncoding
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram

def arrayReadAt (words : List (List Bool)) (i : Nat) (hi : i<words.length) : ArrayReadData :=
  ⟨words.take i,words.drop (i+1),words[i]⟩

theorem arrayReadAt_contents (words : List (List Bool)) (i : Nat) (hi : i<words.length) :
    (arrayReadAt words i hi).before++(arrayReadAt words i hi).value::(arrayReadAt words i hi).after=words := by
  change words.take i++words[i]::words.drop (i+1)=words
  rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem arrayReadAt_code (words : List (List Bool)) (i : Nat) (hi : i<words.length) :
    (arrayReadAt words i hi).code=encodeWords words := by
  rw [ArrayReadData.code,arrayReadAt_contents]

theorem arrayReadAt_index (words : List (List Bool)) (i : Nat) (hi : i<words.length) :
    (arrayReadAt words i hi).before.length=i := by
  simp [arrayReadAt,List.length_take,Nat.min_eq_left hi.le]

theorem arrayReadAt_finRange_value {n : Nat} (entry : Fin n → List Bool) (x : Fin n) :
    (arrayReadAt ((List.finRange n).map entry) x.val (by simpa using x.isLt)).value=entry x := by
  simp [arrayReadAt]

def matrixReadAt {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) : MatrixReadData :=
  let rows := (List.finRange n).map (fun i => encodeWords ((List.finRange n).map (entry i)))
  let row := (List.finRange n).map (entry x)
  let outer := arrayReadAt rows x.val (by simpa [rows] using x.isLt)
  let inner := arrayReadAt row y.val (by simpa [row] using y.isLt)
  ⟨outer.before,outer.after,inner.before,inner.after,inner.value⟩

theorem matrixReadAt_code {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) :
    (matrixReadAt entry x y).code=matrixArray entry := by
  let rows := (List.finRange n).map (fun i => encodeWords ((List.finRange n).map (entry i)))
  let row := (List.finRange n).map (entry x)
  have hx : x.val<rows.length := by simpa [rows] using x.isLt
  have hy : y.val<row.length := by simpa [row] using y.isLt
  have inner := arrayReadAt_code row y.val hy
  have outer := arrayReadAt_code rows x.val hx
  have rowValue : (arrayReadAt rows x.val hx).value=encodeWords row :=
    arrayReadAt_finRange_value (fun i => encodeWords ((List.finRange n).map (entry i))) x
  change encodeWords ((arrayReadAt rows x.val hx).before++
    (arrayReadAt row y.val hy).code::(arrayReadAt rows x.val hx).after)=encodeWords rows
  rw [inner,← rowValue]
  exact outer

theorem matrixReadAt_row_index {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) :
    (matrixReadAt entry x y).rowBefore.length=x.val := by
  exact arrayReadAt_index _ x.val (by simpa using x.isLt)

theorem matrixReadAt_col_index {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) :
    (matrixReadAt entry x y).colBefore.length=y.val := by
  exact arrayReadAt_index _ y.val (by simpa using y.isLt)

theorem matrixReadAt_value {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) :
    (matrixReadAt entry x y).value=entry x y := by
  exact arrayReadAt_finRange_value (entry x) y

def stateReadAt {n : Nat} (state : Flow.SearchState (Fin n)) (x : Fin n) : ArrayReadData :=
  arrayReadAt ((List.finRange n).map (stateWord state)) x.val (by simpa using x.isLt)

theorem stateReadAt_code {n : Nat} (state : Flow.SearchState (Fin n)) (x : Fin n) :
    (stateReadAt state x).code=stateArray state := arrayReadAt_code _ _ _

theorem stateReadAt_value {n : Nat} (state : Flow.SearchState (Fin n)) (x : Fin n) :
    (stateReadAt state x).value=stateWord state x := arrayReadAt_finRange_value _ _

theorem stateReadAt_index {n : Nat} (state : Flow.SearchState (Fin n)) (x : Fin n) :
    (stateReadAt state x).before.length=x.val := arrayReadAt_index _ _ _

end QuartetApprox.MinCut.Word
