module

public import TripartitionFibres.Paths
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

variable {n : ℕ} {G H K : Network n}
attribute [local instance] Network.verticesFinite

structure Relabel (G H : Network n) (e : G.Vertex ≃ H.Vertex) : Prop where
  root : e G.root = H.root
  leaf : ∀ i, e (G.leaf i) = H.leaf i
  edge : ∀ u v, G.arc u v = H.arc (e u) (e v)

theorem ArcIso.symm (h : ArcIso G H) : ArcIso H G := by
  obtain ⟨e,r,l,a⟩ := h
  exact ⟨e.symm, e.symm_apply_eq.mpr r.symm, fun i => e.symm_apply_eq.mpr (l i).symm,
    fun u v => by rw [a]; simp⟩

theorem ArcIso.trans (h : ArcIso G H) (j : ArcIso H K) : ArcIso G K := by
  obtain ⟨e,r,l,a⟩ := h
  obtain ⟨f,s,m,b⟩ := j
  exact ⟨e.trans f, by simp [r,s], fun i => by simp [l,m], fun u v => (a u v).trans (b _ _)⟩

theorem ReachIso.symm (h : ReachIso G H) : ReachIso H G := by
  obtain ⟨e,r,l,a⟩ := h
  exact ⟨e.symm, e.symm_apply_eq.mpr r.symm, fun i => e.symm_apply_eq.mpr (l i).symm,
    fun u v => by rw [a]; simp⟩

theorem ReachIso.trans (h : ReachIso G H) (j : ReachIso H K) : ReachIso G K := by
  obtain ⟨e,r,l,a⟩ := h
  obtain ⟨f,s,m,b⟩ := j
  exact ⟨e.trans f, by simp [r,s], fun i => by simp [l,m], fun u v => (a u v).trans (b _ _)⟩

theorem card_pred (p : G.Vertex → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ v, if p v then 1 else 0 := by rw [sum_boole,Nat.cast_id]

namespace Relabel
variable {e : G.Vertex ≃ H.Vertex} (h : Relabel G H e)
include h

theorem iso : ArcIso G H := ⟨e,h.root,h.leaf,h.edge⟩

theorem symm : Relabel H G e.symm :=
  ⟨e.symm_apply_eq.mpr h.root.symm, fun i => e.symm_apply_eq.mpr (h.leaf i).symm,
    fun u v => by rw [h.edge]; simp⟩

theorem inD (v : G.Vertex) : G.inDegree v = H.inDegree (e v) := by
  unfold Network.inDegree
  rw [card_pred,card_pred]
  apply Fintype.sum_equiv e
  intro x
  simp only [h.edge]

theorem outD (v : G.Vertex) : G.outDegree v = H.outDegree (e v) := by
  unfold Network.outDegree
  rw [card_pred,card_pred]
  apply Fintype.sum_equiv e
  intro x
  simp only [h.edge]

theorem path {u v : G.Vertex} {p : List G.Vertex} (hp : G.path u v p) :
    H.path (e u) (e v) (p.map e) := by
  refine ⟨by simp [hp.1], by simp [hp.2.1], (chain_iff _).mp ?_⟩
  rw [List.isChain_map]
  simpa only [h.edge] using hp.chain

theorem reach (u v : G.Vertex) : G.reaches u v ↔ H.reaches (e u) (e v) := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,h.path hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨_,by simpa only [Equiv.symm_apply_apply] using h.symm.path hp⟩

theorem dom {u v : G.Vertex} (d : G.dominates u v) : H.dominates (e u) (e v) := by
  intro p hp
  have hh := h.symm.path hp
  rw [h.symm.root,Equiv.symm_apply_apply] at hh
  obtain ⟨x,hx,he⟩ := List.mem_map.mp (d _ hh)
  rwa [← he,Equiv.apply_symm_apply]

theorem prof (u : G.Vertex) : G.profile u = H.profile (e u) := by
  refine Prod.ext ?_ ?_
  · ext i
    change i ∈ G.cluster u ↔ i ∈ H.cluster (e u)
    rw [mem_cluster_iff,mem_cluster_iff,h.reach,h.leaf]
  · ext i
    change i ∈ G.strictCluster u ↔ i ∈ H.strictCluster (e u)
    rw [mem_strict_cluster_iff,mem_strict_cluster_iff,← h.leaf]
    exact ⟨h.dom,fun d => by simpa only [Equiv.symm_apply_apply] using h.symm.dom d⟩

theorem binary (a : G.treeChildBinary) : H.treeChildBinary := by
  obtain ⟨hr,ha,h0,h2,hi,ho,hl,hv,ht⟩ := a
  refine ⟨?_,?_,by rw [← h.root,← h.inD,h0],by rw [← h.root,← h.outD,h2],
    ?_,?_,fun i => by rw [← h.leaf,← h.inD,hl],?_,?_⟩
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [← h.root,← h.reach]
    exact hr v
  · intro v p hp
    simpa only [List.length_map] using ha _ _ (h.symm.path hp)
  · intro i j eq
    rw [← h.leaf,← h.leaf] at eq
    exact hi (e.injective eq)
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    simp only [← h.outD,ho,← h.leaf,e.injective.eq_iff]
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [← h.root,← h.inD,← h.outD,Ne,e.injective.eq_iff]
    exact hv v
  · intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [← h.outD]
    intro hp
    obtain ⟨u,hu,hd⟩ := ht v hp
    exact ⟨e u,(h.edge _ _).symm.trans hu,(h.inD _).symm.trans hd⟩

end Relabel

theorem ArcIso.reach (h : ArcIso G H) : ReachIso G H := by
  obtain ⟨e,r,l,a⟩ := h
  exact ⟨e,r,l,(show Relabel G H e from ⟨r,l,a⟩).reach⟩

theorem ArcIso.binary (h : ArcIso G H) (ha : G.treeChildBinary) : H.treeChildBinary := by
  obtain ⟨e,r,l,a⟩ := h
  exact (show Relabel G H e from ⟨r,l,a⟩).binary ha

theorem ArcIso.mult (h : ArcIso G H) : G.multiplicity = H.multiplicity := by
  obtain ⟨e,r,l,a⟩ := h
  have t : Relabel G H e := ⟨r,l,a⟩
  funext key
  apply Fintype.sum_equiv e
  intro x
  rw [t.prof,t.inD]

theorem ArcIso.sup (h : ArcIso G H) : G.support = H.support := by
  unfold Network.support
  rw [h.mult]

end TripartitionFibresChallenge
