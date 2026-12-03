import NetworkMoments.Main

namespace NetworkMoments

open Finset
noncomputable section
variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]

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
  constructor
  · intro h
    have h' := congrArg (fun B : Finset α => B.map e.symm.toEmbedding) h
    simpa using h'
  · intro h
    rw [h]
    simp

end
end NetworkMoments
