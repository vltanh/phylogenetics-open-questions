module

public import TripartitionFibres.Degrees
public import TripartitionFibres.MatchingDefs
public import Mathlib.Data.Finset.Max

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G : Network n}

namespace Network
variable {u v x y : G.Vertex}

theorem cover.arc (h : G.cover u v) (hv : G.Valid) : G.arc u v = true := by
  obtain ⟨p,hp⟩ := h.1
  rcases first_edge hp with ha | ⟨w,hw,hr⟩
  · exact (h.2.1 ha.1).elim
  rcases h.2.2 w (edge_reaches hw) hr with rfl | rfl
  · exact (no_loop hv hw).elim
  · exact hw

theorem cover.unique (h : G.cover u v) (hv : G.Valid) (hx : G.dominates u v) :
    G.inDegree v = 1 := by
  rw [← card_pred]
  apply card_eq_one.mpr
  refine ⟨u,?_⟩
  ext a
  simp only [mem_pred,mem_singleton]
  refine ⟨fun ha => ?_,fun he => he.symm ▸ h.arc hv⟩
  have hb := dominates_reaches hv (dominates_back hx ha h.2.1)
  exact (h.2.2 a hb (edge_reaches ha)).resolve_right (fun he => no_loop hv (he ▸ ha))

theorem exists_cover (h : G.Valid) (hr : G.reaches u v) (hne : u ≠ v) :
    ∃ x, G.reaches u x ∧ G.cover x v := by
  let s := univ.filter fun x => G.reaches u x ∧ G.reaches x v ∧ x ≠ v
  obtain ⟨x,hx,hm⟩ := exists_max_image s (fun w => (G.anc w).card)
    ⟨u,mem_filter.mpr ⟨mem_univ _,reaches_self _,hr,hne⟩⟩
  obtain ⟨_,hu,hv,hx⟩ := mem_filter.mp hx
  refine ⟨x,hu,hv,hx,fun z hz ht => ?_⟩
  by_cases e : z = v
  · exact Or.inr e
  left
  by_contra ne
  exact (anc_lt h hz (Ne.symm ne)).not_ge
    (hm z (mem_filter.mpr ⟨mem_univ _,reaches_trans hu hz,ht,e⟩))

theorem edge_to_one_cover (h : G.Valid) (he : G.arc u v = true)
    (hi : G.inDegree v = 1) : G.cover u v := by
  obtain ⟨x,_,hx⟩ := exists_cover h (edge_reaches he) (fun e => no_loop h (e ▸ he))
  exact unique_parent hi (hx.arc h) he ▸ hx

theorem bypass.later (b : G.bypass u v) (h : G.Valid) :
    ∃ x, G.reaches u x ∧ u ≠ x ∧ G.cover x v := by
  obtain ⟨x,hr,hx⟩ := exists_cover h (edge_reaches b.1) (fun e => no_loop h (e ▸ b.1))
  exact ⟨x,hr,fun e => b.2 (e.symm ▸ hx),hx⟩

theorem bypass.inD (b : G.bypass u v) (h : G.treeChildBinary) :
    G.inDegree v = 2 := by
  have hn : G.inDegree v ≠ 1 := fun hi => b.2 (edge_to_one_cover h.valid b.1 hi)
  have hp := pos_in b.1
  have hg := deg h v
  omega

theorem bypass.outD (b : G.bypass u v) (h : G.treeChildBinary) :
    G.outDegree u = 2 := by
  obtain ⟨x,hx,hd⟩ := child h _ (pos_out b.1)
  have hn : G.outDegree u ≠ 1 := fun e => b.2 (edge_to_one_cover h.valid b.1
    (unique_child e hx b.1 ▸ hd))
  have hp := pos_out b.1
  have hg := deg h u
  omega

theorem pair_forced {α : Type} [DecidableEq α] {s : Finset α} (hc : s.card = 2)
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hx : c ∈ s) :
    c = a ∨ c = b := by
  have hh : ({a,b} : Finset α) = s := eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by simp [hc,hab])
  rw [← hh] at hx
  simpa using hx

theorem bypass.unique_tail (b : G.bypass u v) (c : G.bypass x v)
    (h : G.treeChildBinary) : u = x := by
  obtain ⟨w,_,hne,hw⟩ := b.later h.valid
  rcases pair_forced (s := G.pred v) (b.inD h) (mem_pred.mpr b.1)
      (mem_pred.mpr (hw.arc h.valid)) hne (mem_pred.mpr c.1) with e | e
  · exact e.symm
  · exact (c.2 (e.symm ▸ hw)).elim

theorem bypass.unique_head (b : G.bypass u v) (c : G.bypass u x)
    (h : G.treeChildBinary) : v = x := by
  obtain ⟨w,hw,hd⟩ := child h _ (pos_out b.1)
  have hw' := edge_to_one_cover h.valid hw hd
  have hn : v ≠ w := fun e => b.2 (e.symm ▸ hw')
  rcases pair_forced (s := G.succ u) (b.outD h) (mem_succ.mpr b.1)
      (mem_succ.mpr hw) hn (mem_succ.mpr c.1) with e | e
  · exact e.symm
  · exact (c.2 (e.symm ▸ hw')).elim

theorem cover.same_cluster (c : G.cover u v) (h : G.treeChildBinary)
    (he : G.cluster u = G.cluster v) : G.inDegree v = 1 :=
  c.unique h.valid (reaches_equal_cluster_dom h.valid (visible h u) he.symm c.1)

theorem same_cluster_ordinary (h : G.treeChildBinary) (hr : G.reaches u v)
    (hne : u ≠ v) (he : G.cluster u = G.cluster v) : G.inDegree v = 1 := by
  obtain ⟨x,hx,hc⟩ := exists_cover h.valid hr hne
  exact hc.same_cluster h (Subset.antisymm (he ▸ reaches_cluster_subset hx)
    (reaches_cluster_subset hc.1))

theorem cover.share (c : G.cover u v) (h : G.treeChildBinary) :
    G.inDegree v = 1 ↔ ∃ i, i ∈ G.strictCluster u ∧ i ∈ G.strictCluster v := by
  constructor
  · intro hv
    obtain ⟨i,hi⟩ := visible h v
    exact ⟨i,dominates_cluster_subset (dom_child h.2.2.1 hv (c.arc h.valid)) hi,hi⟩
  · rintro ⟨i,hi,hj⟩
    exact c.unique h.valid (dominates_of_reaches_common_descendant h.valid c.1
      (dominates_reaches h.valid ((mem_strict_cluster_iff _ _).mp hj))
      ((mem_strict_cluster_iff _ _).mp hi))

end Network

end TripartitionFibresChallenge
