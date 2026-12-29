module

public import NetworkMoments.Main

@[expose] public section

namespace NetworkMoments

open Finset
noncomputable section
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

omit [Fintype V] [DecidableEq α] in
theorem graphCluster_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (v : V) :
    graphCluster E (fun x => leaf (e.symm x)) v =
      (graphCluster E leaf v).map e.toEmbedding := by
  classical
  ext x
  simp [graphCluster, Finset.mem_map_equiv]

theorem graphMultiplicity_relabel (E : V → V → Prop) (leaf : α → V)
    (e : Equiv.Perm α) (A : Finset α) :
    graphMultiplicity E (fun x => leaf (e.symm x)) A =
      graphMultiplicity E leaf (A.map e.symm.toEmbedding) := by
  classical
  unfold graphMultiplicity
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, graphCluster_relabel]
  exact e.finsetCongr.eq_symm_apply.symm

end
end NetworkMoments
