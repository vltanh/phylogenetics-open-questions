module
public import QuartetApprox.MinCutWordAugmentCounter
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentCounter
open WordProgram

theorem change_runs_saved {K n : Nat} (up : Bool) (slot : Fin 11 → Fin (K+1))
    (hi : Function.Injective slot) (entry : Fin n → Fin n → List Bool) (x y : Fin n)
    (k S : Nat) (r : RegisterFile K) (bound : ∀ i : Fin 11,(r (slot i)).length≤S)
    (matrix : r (slot 0)=matrixArray entry) (row : r (slot 1)=nodeWord x) (col : r (slot 2)=nodeWord y)
    (entryWord : entry x y=List.replicate k true) (newBound : nextValue up k≤S)
    (newSize : (matrixArray (AugmentMatrix.replace entry x y (List.replicate (nextValue up k) true))).length≤S) :
    ((program up).mapRegisters slot).Runs (200*(S+1)) r (fun final =>
      final (slot 0)=matrixArray (AugmentMatrix.replace entry x y (List.replicate (nextValue up k) true)) ∧
      (∀ j : Fin (K+1),(¬∃ i∈writes,slot i=j) → final j=r j) ∧
      ∀ i : Fin 11,(final (slot i)).length≤S) := by
  let localFile : RegisterFile 10 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := change_runs up entry x y k S localFile bound matrix row col entryWord newBound newSize
  have hp := eval_mapRegisters (program up) slot hi r (200*(S+1)) ⟨(program up).start,localFile⟩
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

end QuartetApprox.MinCut.Word.AugmentCounter
