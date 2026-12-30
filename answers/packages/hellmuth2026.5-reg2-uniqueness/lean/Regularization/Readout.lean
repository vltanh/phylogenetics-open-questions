module

public import Regularization.ReachDefs

public noncomputable section

namespace Regularization

open Finset

variable {Leaf : Type*}

/-- The finite order turns uniqueness among minimal common ancestors into leastness. -/
theorem unique_minimal_iff (G : DAG Leaf) (A : Finset Leaf) (v : G.Vertex) :
    G.IsLCA A v ↔ Minimal (fun w => w ∈ G.ancestors A) v ∧
      ∀ w, Minimal (fun t => t ∈ G.ancestors A) w → w = v := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun _ hw _ => h.2 hw⟩, fun w hw =>
      le_antisymm (hw.2 h.1 (h.2 hw.1)) (h.2 hw.1)⟩
  · rintro ⟨hv, unique⟩
    refine ⟨hv.1, ?_⟩
    intro y hy
    obtain ⟨w, hwy, hw⟩ := (Set.toFinite (G.ancestors A)).exists_le_minimal hy
    exact (unique w hw) ▸ hwy

theorem tip_is_lca (G : DAG Leaf) (x : Leaf) : G.IsLCA {x} (G.tip x) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact le_rfl
  · intro v hv
    exact hv x (mem_singleton_self x)

variable [Fintype Leaf]

theorem mem_cluster (G : DAG Leaf) (x : Leaf) (v : G.Vertex) :
    x ∈ G.cluster v ↔ G.tip x ≤ v := by
  classical
  simp [DAG.cluster]

theorem lca_lower_iff (G : DAG Leaf) {A : Finset Leaf} {v w : G.Vertex}
    (h : G.IsLCA A v) : v ≤ w ↔ A ⊆ G.cluster w := by
  constructor
  · exact fun hvw x hx => (mem_cluster G x w).mpr ((h.1 x hx).trans hvw)
  · exact fun hw => h.2 fun x hx => (mem_cluster G x w).mp (hw hx)

theorem cluster_mono (G : DAG Leaf) {v w : G.Vertex} (h : v ≤ w) :
    G.cluster v ⊆ G.cluster w :=
  fun x hx => (mem_cluster G x w).mpr (((mem_cluster G x v).mp hx).trans h)

variable [DecidableEq Leaf]

theorem row_spec (G : DAG Leaf) (p : PairMask Leaf) (a : Finset Leaf) :
    G.table p = some a ↔ ∃ v, G.IsLCA p.val v ∧ G.cluster v = a := by
  classical
  unfold DAG.table
  split
  · rename_i h
    constructor
    · exact fun eq => ⟨h.choose, h.choose_spec, Option.some.inj eq⟩
    · rintro ⟨v, hv, rfl⟩
      rw [IsLeast.unique h.choose_spec hv]
  · rename_i h
    constructor
    · simp
    · rintro ⟨v, hv, _⟩
      exact (h ⟨v,hv⟩).elim

theorem table_closed (G : DAG Leaf) : Closed G.table := by
  constructor
  · intro p a hp
    obtain ⟨v, hv, rfl⟩ := (row_spec G p a).mp hp
    exact (lca_lower_iff G hv).mp le_rfl
  · intro q b hq p a hp ha
    obtain ⟨w, hw, rfl⟩ := (row_spec G q b).mp hq
    obtain ⟨v, hv, rfl⟩ := (row_spec G p a).mp hp
    exact cluster_mono G ((lca_lower_iff G hv).mpr ha)

theorem sparse_readout (G : DAG Leaf) (p q : PairMask Leaf) :
    Sparse G.table p q ↔ G.sparse p q := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,b,hp,hq,h⟩
    obtain ⟨v,hv,rfl⟩ := (row_spec G p a).mp hp
    obtain ⟨w,hw,rfl⟩ := (row_spec G q b).mp hq
    exact ⟨v,w,hv,hw,(lca_lower_iff G hv).mpr h⟩
  · rintro ⟨v,w,hv,hw,h⟩
    exact ⟨_, _, (row_spec G p _).mpr ⟨v,hv,rfl⟩,
      (row_spec G q _).mpr ⟨w,hw,rfl⟩, (lca_lower_iff G hv).mp h⟩

theorem graph_exact (G : DAG Leaf) : ExactView G.sparse G.table :=
  ⟨table_closed G, sparse_readout G⟩

end Regularization
