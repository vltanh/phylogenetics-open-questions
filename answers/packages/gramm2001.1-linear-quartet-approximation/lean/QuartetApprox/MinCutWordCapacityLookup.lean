module
public import QuartetApprox.MinCutWordCapacityData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Capacity
open WordProgram

def vertexReadAt (vs : List Nat) (x : Fin vs.length) : ArrayReadData :=
  arrayReadAt (vs.map (fun k => List.replicate k true)) x.val (by simpa using x.isLt)

theorem vertexReadAt_value (vs : List Nat) (x : Fin vs.length) :
    (vertexReadAt vs x).value=List.replicate vs[x] true := by simp [vertexReadAt,arrayReadAt]

theorem vertexReadAt_code (vs : List Nat) (x : Fin vs.length) :
    (vertexReadAt vs x).code=verticesWord vs := arrayReadAt_code _ _ _

theorem vertexReadAt_index (vs : List Nat) (x : Fin vs.length) :
    (vertexReadAt vs x).before.length=x.val := arrayReadAt_index _ _ _

/-- Read the actual source Nat label at one saved compact position. No
compact-index replacement of the source labels is made. -/
theorem vertex_runs {K : Nat} (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (x : Fin vs.length) (S : Nat) (r : RegisterFile K) (small : WordBound S r)
    (source : r (slot 0)=verticesWord vs) (index : r (slot 1)=List.replicate x.val true) :
    (arrayProgram slot).Runs (33*(S+1)) r (fun final =>
      final (slot 3)=List.replicate vs[x] true ∧
      (∀ j,j≠slot 2 → j≠slot 3 → j≠slot 4 → j≠slot 5 → final j=r j) ∧ WordBound S final) := by
  let d := vertexReadAt vs x
  have hsource : r (slot 0)=encodeWords (d.before++d.value::d.after) := source.trans (vertexReadAt_code vs x).symm
  have hindex : r (slot 1)=List.replicate d.before.length true := by rw [vertexReadAt_index]; exact index
  have he := eval_array_linear slot hi d.before d.after d.value r S small hsource hindex
  refine ⟨_,he,?_,array_frame slot hi _ _ _,?_⟩
  · exact (array_value slot hi d.after d.value r).trans (vertexReadAt_value vs x)
  · exact arrayRegisters_size slot hi d.before d.after d.value r S small hsource

end QuartetApprox.MinCut.Word.Capacity
