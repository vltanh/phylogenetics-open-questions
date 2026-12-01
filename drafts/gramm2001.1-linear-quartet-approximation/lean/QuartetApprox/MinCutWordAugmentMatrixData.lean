module
public import QuartetApprox.MinCutWordAugmentMatrixRun
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentMatrix
open WordProgram

def replace {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) (new : List Bool) :=
  Function.update entry x (Function.update (entry x) y new)

theorem replace_code {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n) (new : List Bool) :
    matrixArray (replace entry x y new)=
      encodeWords ((matrixReadAt entry x y).rowBefore++
        encodeWords ((matrixReadAt entry x y).colBefore++new::(matrixReadAt entry x y).colAfter)::
          (matrixReadAt entry x y).rowAfter) := by
  have hrow : (List.finRange n).map (Function.update (entry x) y new)=
      (matrixReadAt entry x y).colBefore++new::(matrixReadAt entry x y).colAfter := by
    rw [finRange_map_update]
    rfl
  have hrows : (fun u => encodeWords ((List.finRange n).map (replace entry x y new u)))=
      Function.update (fun u => encodeWords ((List.finRange n).map (entry u))) x
        (encodeWords ((List.finRange n).map (Function.update (entry x) y new))) := by
    funext u
    by_cases hu : u=x
    · subst u
      simp only [replace,Function.update_self]
    · simp only [replace,Function.update_of_ne hu]
  unfold matrixArray
  rw [hrows,finRange_map_update,hrow]
  rfl

theorem runs_entry {n : Nat} (entry : Fin n → Fin n → List Bool) (x y : Fin n)
    (new : List Bool) (r : RegisterFile 10) (S : Nat) (bound : WordBound S r)
    (matrix : r 0=matrixArray entry) (row : r 1=nodeWord x) (col : r 2=nodeWord y) (value : r 3=new)
    (newSize : (matrixArray (replace entry x y new)).length≤S) :
    program.Runs (120*(S+1)) r (fun final =>
      final 0=matrixArray (replace entry x y new) ∧ StreamFrame writes final r ∧ WordBound S final) := by
  let d := matrixReadAt entry x y
  have hmatrix : r 0=encodeWords (d.rowBefore++encodeWords (d.colBefore++d.value::d.colAfter)::d.rowAfter) :=
    matrix.trans (matrixReadAt_code entry x y).symm
  have hrow : r 1=List.replicate d.rowBefore.length true := by
    rw [matrixReadAt_row_index]
    exact row
  have hcol : r 2=List.replicate d.colBefore.length true := by
    rw [matrixReadAt_col_index]
    exact col
  have hsize : (encodeWords (d.rowBefore++encodeWords (d.colBefore++new::d.colAfter)::d.rowAfter)).length≤S := by
    rw [← replace_code]
    exact newSize
  have hr := runs_matrix d.rowBefore d.rowAfter d.colBefore d.colAfter d.value new r S bound
    hmatrix hrow hcol value hsize
  apply hr.post
  intro final hf
  rw [hf.1]
  exact ⟨(output_value _ _ _ _ _ _ _).trans (replace_code entry x y new).symm,
    output_frame _ _ _ _ _ _ _,by simpa only [hf.1] using hf.2⟩

theorem runs_entry_saved {K n : Nat} (slot : Fin 11 → Fin (K+1)) (hi : Function.Injective slot)
    (entry : Fin n → Fin n → List Bool) (x y : Fin n) (new : List Bool)
    (r : RegisterFile K) (S : Nat) (bound : ∀ i : Fin 11,(r (slot i)).length≤S)
    (matrix : r (slot 0)=matrixArray entry) (row : r (slot 1)=nodeWord x)
    (col : r (slot 2)=nodeWord y) (value : r (slot 3)=new)
    (newSize : (matrixArray (replace entry x y new)).length≤S) :
    (program.mapRegisters slot).Runs (120*(S+1)) r (fun final =>
      final (slot 0)=matrixArray (replace entry x y new) ∧
      (∀ j : Fin (K+1),(¬∃ i∈writes,slot i=j) → final j=r j) ∧
      ∀ i : Fin 11,(final (slot i)).length≤S) := by
  let localFile : RegisterFile 10 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := runs_entry entry x y new localFile S bound matrix row col value newSize
  have hp := eval_mapRegisters program slot hi r (120*(S+1)) ⟨program.start,localFile⟩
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

end QuartetApprox.MinCut.Word.AugmentMatrix
