module

public import TripartitionFibres.Anchors

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}
open Network

def Shared (G H : Network n) (x : G.Vertex) (y : H.Vertex) :=
  (G.ends x ∧ H.ends y ∧ G.profile x = H.profile y) ∨
  (x ∈ G.retics ∧ y ∈ H.retics ∧ G.profile x = H.profile y) ∨
  ∃ v w, G.bypass x v ∧ H.bypass y w ∧ G.profile v = H.profile w

theorem shared_total (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) (x : G.Vertex) : ∃ y, Shared G H x y := by
  by_cases hm : x ∈ G.retics
  · obtain ⟨y,hy⟩ := retic_match h t e hm
    exact ⟨y,Or.inr (Or.inl ⟨hm,hy⟩)⟩
  by_cases hs : x ∈ G.senders
  · obtain ⟨v,hv⟩ := mem_senders.mp hs
    obtain ⟨y,w,hy⟩ := bypass_match h t e hv
    exact ⟨y,Or.inr (Or.inr ⟨v,w,hv,hy⟩)⟩
  have hx := (ends_iff h).mpr ⟨hm,hs⟩
  obtain ⟨y,hy⟩ := end_match h t e hx
  exact ⟨y,Or.inl ⟨hx,hy⟩⟩

namespace Shared
variable {x : G.Vertex} {y z : H.Vertex}

theorem symm (a : Shared G H x y) : Shared H G y x := by
  rcases a with ⟨hx,hy,e⟩ | ⟨hx,hy,e⟩ | ⟨v,w,b,c,e⟩
  · exact Or.inl ⟨hy,hx,e.symm⟩
  · exact Or.inr (Or.inl ⟨hy,hx,e.symm⟩)
  · exact Or.inr (Or.inr ⟨w,v,c,b,e.symm⟩)

theorem sender_not (h : G.treeChildBinary) {v : G.Vertex}
    (b : G.bypass x v) : x ∉ G.retics := by
  have := deg h x
  have := b.outD h
  rw [mem_retics]
  omega

theorem anchor (a : Shared G H x y) (h : G.treeChildBinary) (hx : G.ends x) :
    H.ends y ∧ G.profile x = H.profile y := by
  rcases a with ⟨_,hy,e⟩ | ⟨hr,_⟩ | ⟨v,_,b,_⟩
  · exact ⟨hy,e⟩
  · exact ((ends_iff h).mp hx).1 hr |>.elim
  · exact ((ends_iff h).mp hx).2 (mem_senders.mpr ⟨v,b⟩) |>.elim

theorem retic (a : Shared G H x y) (h : G.treeChildBinary) (hx : x ∈ G.retics) :
    y ∈ H.retics ∧ G.profile x = H.profile y := by
  rcases a with ⟨hr,_⟩ | ⟨_,hy,e⟩ | ⟨_,_,b,_⟩
  · exact ((ends_iff h).mp hr).1 hx |>.elim
  · exact ⟨hy,e⟩
  · exact (sender_not h b hx).elim

theorem short (a : Shared G H x y) (h : G.treeChildBinary) {v : G.Vertex}
    (b : G.bypass x v) : ∃ w, H.bypass y w ∧ G.profile v = H.profile w := by
  rcases a with ⟨hr,_⟩ | ⟨hr,_⟩ | ⟨u,w,c,d,e⟩
  · exact ((ends_iff h).mp hr).2 (mem_senders.mpr ⟨v,b⟩) |>.elim
  · exact (sender_not h b hr).elim
  · exact ⟨w,d,(b.unique_head c h).symm ▸ e⟩

theorem unique (a : Shared G H x y) (b : Shared G H x z) (h : G.treeChildBinary)
    (t : H.treeChildBinary) : y = z := by
  rcases b with ⟨hx,hz,e⟩ | ⟨hx,hz,e⟩ | ⟨v,w,c,d,e⟩
  · obtain ⟨hy,he⟩ := a.anchor h hx
    exact ends.unique t hy hz (congrArg Prod.fst (he.symm.trans e))
  · obtain ⟨hy,he⟩ := a.retic h hx
    exact retic_unique t hy hz (congrArg Prod.fst (he.symm.trans e))
  · obtain ⟨u,hy,he⟩ := a.short h c
    have eu := retic_unique t (mem_retics.mpr (hy.inD t)) (mem_retics.mpr (d.inD t))
      (congrArg Prod.fst (he.symm.trans e))
    exact hy.unique_tail (eu.symm ▸ d) t

end Shared

structure Skeleton (G H : Network n) (e : G.Vertex ≃ H.Vertex) : Prop where
  left : G.treeChildBinary
  right : H.treeChildBinary
  support : G.support = H.support
  same : ∀ u, Shared G H u (e u)

theorem make_skeleton (h : G.treeChildBinary) (t : H.treeChildBinary)
    (e : G.support = H.support) : ∃ f, Skeleton G H f := by
  choose f hf using shared_total h t e
  have hi : Function.Bijective f := by
    constructor
    · intro u v he
      exact (hf u).symm.unique (by rw [he]; exact (hf v).symm) t h
    · intro y
      obtain ⟨x,hx⟩ := shared_total t h e.symm y
      exact ⟨x,(hf x).unique hx.symm h t⟩
  exact ⟨Equiv.ofBijective f hi,h,t,e,hf⟩

namespace Skeleton
variable {e : G.Vertex ≃ H.Vertex} (a : Skeleton G H e) {u v x : G.Vertex}
include a

theorem symm : Skeleton H G e.symm :=
  ⟨a.right,a.left,a.support.symm,fun x => by simpa using (a.same (e.symm x)).symm⟩

theorem anchor (hu : G.ends u) :
    H.ends (e u) ∧ G.profile u = H.profile (e u) := (a.same u).anchor a.left hu

theorem retic (hu : u ∈ G.retics) :
    e u ∈ H.retics ∧ G.profile u = H.profile (e u) := (a.same u).retic a.left hu

theorem short (b : G.bypass u v) : H.bypass (e u) (e v) := by
  obtain ⟨w,d,he⟩ := (a.same u).short a.left b
  obtain ⟨hv,hp⟩ := a.retic (mem_retics.mpr (b.inD a.left))
  have eq := retic_unique a.right hv (mem_retics.mpr (d.inD a.right))
    (congrArg Prod.fst (hp.symm.trans he))
  exact eq.symm ▸ d

theorem primary (hv : v ∈ G.retics) (c : G.cover x v) :
    H.cover (e x) (e v) := by
  obtain ⟨hy,ey⟩ := a.retic hv
  obtain ⟨hx,ex⟩ := a.anchor (mem_forks.mp (c.to_hybrid a.left (mem_retics.mp hv))).1
  obtain ⟨w,hw,ew⟩ := covers_correspond a.left a.right a.support hv hy ey c
  have hw' := (mem_forks.mp (hw.to_hybrid a.right (mem_retics.mp hy))).1
  exact (ends.unique a.right hw' hx (congrArg Prod.fst (ew.symm.trans ex))) ▸ hw

theorem leaf (i : Fin n) : e (G.leaf i) = H.leaf i := by
  obtain ⟨h,he⟩ := a.anchor (ends.leaf G i)
  have hr : H.reaches (e (G.leaf i)) (H.leaf i) := by
    rw [← mem_cluster_iff]
    unfold cluster
    rw [← he]
    exact (mem_cluster_iff _ _).mpr (reaches_self _)
  have hc : H.cluster (e (G.leaf i)) ⊆ H.cluster (H.leaf i) := by
    intro j hj
    unfold cluster at hj
    rw [← he] at hj
    have eq := tip_dead (leaf_out a.left i) ((mem_cluster_iff _ _).mp hj)
    rw [← a.left.2.2.2.2.1 eq]
    exact (mem_cluster_iff _ _).mpr (reaches_self _)
  exact ends.unique a.right h (ends.leaf H i) (Subset.antisymm hc (reaches_cluster_subset hr))

end Skeleton

end TripartitionFibresChallenge
