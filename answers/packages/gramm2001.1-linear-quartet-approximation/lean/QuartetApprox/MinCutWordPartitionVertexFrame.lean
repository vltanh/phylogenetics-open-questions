module
public import QuartetApprox.MinCutWordPartitionVertex
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionVertex
open WordProgram

theorem program_runs_saved {K : Nat} (slot : Fin 11 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (paths : List (List Bool)) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 11,(r (slot i)).length≤S)
    (source : r (slot 0)=Capacity.verticesWord vs) (pathSource : r (slot 1)=encodeWords paths)
    (lengths : paths.length=vs.length) :
    (program.mapRegisters slot).Runs (100*(S+1)^2) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧
      final (slot 2)=Capacity.verticesWord (Partition.selectVertices true vs paths) ∧
      final (slot 3)=Capacity.verticesWord (Partition.selectVertices false vs paths) ∧
      (∀ i : Fin 11,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 10 := fun i => r (slot i)
  obtain ⟨final,he,hp⟩ := program_runs vs paths S localFile small source pathSource lengths
  have hmap := eval_mapRegisters program slot hi r (100*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hmap
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hmap
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.1
  · intro i; simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2 i
  · intro j hj; exact Function.extend_apply' _ _ _ hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.PartitionVertex
