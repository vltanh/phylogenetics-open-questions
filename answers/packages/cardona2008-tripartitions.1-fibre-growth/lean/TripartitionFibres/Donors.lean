module

public import TripartitionFibres.Alignment

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G H : Network n}
open Network

namespace Network

@[simp] theorem mem_senders {u : G.Vertex} : u ∈ G.senders ↔ ∃ v, G.bypass u v :=
  by simp [senders]

theorem target_bij (h : G.treeChildBinary) :
    ∃ t : G.Vertex → G.Vertex,
      (∀ x ∈ G.senders, G.bypass x (t x)) ∧
      Set.InjOn t ↑G.senders ∧ G.senders.image t ⊆ G.retics := by
  have aux (x : G.Vertex) : ∃ y, x ∈ G.senders → G.bypass x y := by
    by_cases hs : x ∈ G.senders
    · obtain ⟨y,hy⟩ := mem_senders.mp hs
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun hh => (hs hh).elim⟩
  choose t ht using aux
  refine ⟨t,ht,?_,?_⟩
  · intro x hx y hy he
    exact (ht x hx).unique_tail (he.symm ▸ ht y hy) h
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_retics.mpr ((ht x hx).inD h)

theorem sender_bound (h : G.treeChildBinary) : G.senders.card ≤ G.retics.card := by
  obtain ⟨t,_,hi,hs⟩ := target_bij h
  exact (card_image_of_injOn hi).symm.le.trans (card_le_card hs)

def earliest (G : Network n) (v : G.Vertex) : Prop :=
  ∀ w, G.reaches w v → w ≠ v → G.inDegree w ≠ 2

theorem forced (h : G.treeChildBinary) (hn : 2 ≤ n) (hc : n - 1 ≤ G.senders.card) :
    ∃ u v, G.bypass u v ∧ G.earliest v := by
  obtain ⟨t,ht,hi,hs⟩ := target_bij h
  have he : G.senders.image t = G.retics := by
    apply eq_of_subset_of_card_le hs
    rw [card_image_of_injOn hi]
    have := retic_bound h
    omega
  have hp : G.retics.Nonempty := by
    rw [← card_pos,← he,card_image_of_injOn hi]
    omega
  obtain ⟨v,hv,hm⟩ := exists_min_image _ (fun x => (G.anc x).card) hp
  rw [← he] at hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact ⟨u,t u,ht u hu,fun w hw hne hd =>
    (anc_lt h.valid hw hne).not_ge (hm w (mem_retics.mpr hd))⟩

theorem anc_ordinary_dominates (h : G.treeChildBinary) {v u p : G.Vertex}
    (he : G.earliest v) (hu : G.reaches u p) (hp : G.reaches p v)
    (hn : p ≠ v) : G.dominates u p := by
  induction p using WellFounded.induction (measure (fun x => (G.anc x).card)).wf with
  | h p ih =>
    by_cases a : u = p
    · exact a.symm ▸ dominates_self _
    obtain ⟨x,hx,hc⟩ := exists_cover h.valid hu a
    have hxp := hc.arc h.valid
    have hd : G.inDegree p = 1 := by
      have hi := he p hp hn
      have := deg h p
      have := pos_in hxp
      omega
    exact dominates_trans (ih x (step_lt h.valid hxp) hx (reaches_trans hc.1 hp)
      (fun eq => hc.2.1 (reaches_antisymm h.valid hc.1 (eq.symm ▸ hp))))
      (dom_child h.2.2.1 hd hxp)

theorem bypass.dominates_early {u v : G.Vertex} (b : G.bypass u v)
    (h : G.treeChildBinary) (he : G.earliest v) : G.dominates u v := by
  obtain ⟨p,hp,hn,hc⟩ := b.later h.valid
  refine dominates_step (fun e => (pos_in b.1).ne' (e.symm ▸ h.2.2.1)) (fun x hx => ?_)
  rcases pair_forced (s := G.pred v) (b.inD h) (mem_pred.mpr b.1)
      (mem_pred.mpr (hc.arc h.valid)) hn (mem_pred.mpr hx) with e | e
  · exact e.symm ▸ dominates_self _
  · exact e.symm ▸ anc_ordinary_dominates h he hp hc.1 hc.2.1

end Network

namespace Aligned
variable {e : G.Vertex ≃ H.Vertex} (a : Aligned G H e)
include a

theorem symm : Aligned H G e.symm :=
  ⟨fun v => by rw [a.prof];simp,fun v => by rw [a.inD];simp,
   fun u v => by rw [a.reach];simp,e.symm_apply_eq.mpr a.root.symm,
   fun i => e.symm_apply_eq.mpr (a.leaf i).symm⟩

theorem cover (u v : G.Vertex) : G.cover u v ↔ H.cover (e u) (e v) := by
  unfold Network.cover
  rw [a.reach,Ne,Ne,e.injective.eq_iff,← e.forall_congr_right]
  simp only [a.reach,e.injective.eq_iff]

theorem outD (h : G.treeChildBinary) (t : H.treeChildBinary) (u : G.Vertex) :
    G.outDegree u = H.outDegree (e u) := by
  have ht : G.outDegree u = 0 ↔ H.outDegree (e u) = 0 := by
    simp only [binary_pos h,binary_pos t,← a.leaf,e.injective.eq_iff]
  have := deg h u
  have := deg t (e u)
  have := a.inD u
  omega

theorem dom (h : G.treeChildBinary) (t : H.treeChildBinary)
    {u v : G.Vertex} (d : G.dominates u v) : H.dominates (e u) (e v) := by
  obtain ⟨i,hi⟩ := visible h v
  have hj := dominates_cluster_subset d hi
  unfold strictCluster at hi hj
  rw [a.prof] at hi hj
  exact dominates_of_reaches_common_descendant t.valid ((a.reach _ _).mp (dominates_reaches h.valid d))
    (dominates_reaches t.valid ((mem_strict_cluster_iff _ _).mp hi))
    ((mem_strict_cluster_iff _ _).mp hj)

theorem early {v : G.Vertex} (he : G.earliest v) : H.earliest (e v) := by
  intro x hx hn hd
  obtain ⟨w,rfl⟩ := e.surjective x
  exact he w ((a.reach _ _).mpr hx) (fun e' => hn (congrArg e e')) ((a.inD w).trans hd)

theorem fixed (h : G.treeChildBinary) (t : H.treeChildBinary)
    {u x v : G.Vertex} (he : G.earliest v)
    (b : G.bypass u v) (c : H.bypass (e x) (e v)) : u = x := by
  have hd := a.dom h t (b.dominates_early h he)
  have hd' := a.symm.dom t h (c.dominates_early t (a.early he))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hd'
  exact reaches_antisymm h.valid
    ((a.reach _ _).mpr (dominates_reaches t.valid (dominates_back hd c.1
      (e.injective.ne (fun eq => no_loop h.valid (eq ▸ b.1))))))
    (dominates_reaches h.valid (dominates_back hd' b.1 (fun eq => no_loop t.valid
      ((congrArg e eq) ▸ c.1))))

end Aligned

namespace Aligned
variable {e : G.Vertex ≃ H.Vertex} (a : Aligned G H e)
include a

theorem lift_head (h : G.treeChildBinary) {u v : G.Vertex}
    (b : G.bypass u v) : ∃ x, H.bypass (e x) (e v) := by
  by_contra hn
  have hs : H.pred (e v) ⊆ (G.pred v).map e.toEmbedding := by
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have he := mem_pred.mp hy
    have hc : H.cover (e x) (e v) := by_contradiction fun c => hn ⟨x,he,c⟩
    exact mem_map.mpr ⟨x,mem_pred.mpr (((a.cover _ _).mpr hc).arc h.valid),rfl⟩
  have he := eq_of_subset_of_card_le hs (by rw [card_map,Network.card_pred,Network.card_pred,a.inD])
  have hi : e u ∈ H.pred (e v) := he.symm ▸ mem_map.mpr ⟨u,mem_pred.mpr b.1,rfl⟩
  exact hn ⟨u,mem_pred.mp hi,fun hc => b.2 ((a.cover _ _).mpr hc)⟩

theorem sender (h : G.treeChildBinary) (t : H.treeChildBinary) {u : G.Vertex}
    (hu : u ∈ G.senders) : e u ∈ H.senders := by
  obtain ⟨v,b⟩ := mem_senders.mp hu
  by_contra hn
  have hs : H.succ (e u) ⊆ (G.succ u).map e.toEmbedding := by
    intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have he := mem_succ.mp hy
    have hc : H.cover (e u) (e x) :=
      by_contradiction fun c => hn (mem_senders.mpr ⟨_,he,c⟩)
    exact mem_map.mpr ⟨x,mem_succ.mpr (((a.cover _ _).mpr hc).arc h.valid),rfl⟩
  have he := eq_of_subset_of_card_le hs (by rw [card_map,card_succ,card_succ,a.outD h t])
  have hi : e v ∈ H.succ (e u) := he.symm ▸ mem_map.mpr ⟨v,mem_succ.mpr b.1,rfl⟩
  exact hn (mem_senders.mpr ⟨e v,mem_succ.mp hi,fun hc => b.2 ((a.cover _ _).mpr hc)⟩)

def Assignment (G H : Network n) (e : G.Vertex ≃ H.Vertex) (p : Equiv.Perm ↥G.senders) :=
  ∀ (x : ↥G.senders) y, G.bypass x.val y → H.bypass (e (p x).val) (e y)

theorem assign (h : G.treeChildBinary) (t : H.treeChildBinary) :
    ∃ p, Assignment G H e p := by
  have aux (u : ↥G.senders) : ∃ x : ↥G.senders, ∀ v, G.bypass u.val v →
      H.bypass (e x.val) (e v) := by
    obtain ⟨v,b⟩ := mem_senders.mp u.property
    obtain ⟨x,hx⟩ := a.lift_head h b
    have hm := a.symm.sender t h (mem_senders.mpr ⟨_,hx⟩)
    rw [Equiv.symm_apply_apply] at hm
    exact ⟨⟨x,hm⟩,fun w hw => by rw [← b.unique_head hw h];exact hx⟩
  choose f hf using aux
  have hi : Function.Injective f := by
    intro u w h'
    obtain ⟨v,b⟩ := mem_senders.mp u.property
    obtain ⟨z,c⟩ := mem_senders.mp w.property
    have hb := hf u v b
    rw [h'] at hb
    have he := e.injective (hb.unique_head (hf w z c) t)
    exact Subtype.ext (b.unique_tail (he.symm ▸ c) h)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩), hf⟩

theorem same_edges {K : Network n} {g : G.Vertex ≃ K.Vertex}
    (t : H.treeChildBinary) (k : K.treeChildBinary) (c : Aligned G K g)
    {p : Equiv.Perm ↥G.senders} (b : Assignment G H e p) (d : Assignment G K g p)
    {u v : G.Vertex} (he : H.arc (e u) (e v) = true) : K.arc (g u) (g v) = true := by
  by_cases hc : H.cover (e u) (e v)
  · exact ((c.cover _ _).mp ((a.cover _ _).mpr hc)).arc k.valid
  have hb : H.bypass (e u) (e v) := ⟨he,hc⟩
  obtain ⟨x,hx⟩ := a.symm.lift_head t hb
  rw [Equiv.symm_apply_apply] at hx
  let y : ↥G.senders := ⟨e.symm x,mem_senders.mpr ⟨_,hx⟩⟩
  have eq := e.injective (hb.unique_tail (b y v hx) t)
  rw [eq]
  exact (d y v hx).1

theorem unique {K : Network n} {g : G.Vertex ≃ K.Vertex}
    (t : H.treeChildBinary) (k : K.treeChildBinary) (c : Aligned G K g)
    {p : Equiv.Perm ↥G.senders} (b : Assignment G H e p) (d : Assignment G K g p) :
    ArcIso H K := by
  refine ⟨e.symm.trans g, by simp [← a.root,c.root],fun i => by simp [← a.leaf,c.leaf],?_⟩
  intro x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact Bool.eq_iff_iff.mpr ⟨a.same_edges t k c b d,c.same_edges k t a d b⟩
end Aligned

end TripartitionFibresChallenge
