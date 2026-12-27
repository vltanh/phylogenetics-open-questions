module

public import TripartitionFibres.Donors

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TripartitionFibresChallenge

attribute [local instance] Network.verticesFinite
variable {n : ℕ} {G : Network n}

theorem partition_count {V : Type} [Fintype V] (P Q R : V → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h : ∀ x, P x ↔ Q x ∨ R x)
    (dis : ∀ x, Q x → ¬ R x) (uniq : ∀ x y, R x → R y → x = y) :
    (univ.filter P).card = (univ.filter Q).card + if ∃ x, R x then 1 else 0 := by
  classical
  have he : univ.filter P = univ.filter Q ∪ univ.filter R := by
    ext v
    simp [h]
  have hd : Disjoint (univ.filter Q) (univ.filter R) := by
    rw [disjoint_left]
    exact fun {x} hx hy => dis x (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [he,card_union_of_disjoint hd]
  by_cases hr : ∃ x, R x
  · rw [ite_eq_left hr]
    obtain ⟨x,hx⟩ := hr
    have he : (univ.filter R).card = 1 := by
      refine card_eq_one.mpr ⟨x,?_⟩
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun hy => uniq y x hy hx,fun e => e.symm ▸ hx⟩
    rw [he]
  · simp [show univ.filter R = ∅ from by ext x;simp;exact fun e => hr ⟨x,e⟩,hr]

namespace Network
variable {p : Equiv.Perm ↥G.senders} {x y u v : G.Vertex}

theorem chosen.allowed (h : G.chosen p x y) (ha : G.accepts p) : G.compatible x y := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ha _ _ hz

theorem chosen.from_sender (h : G.chosen p x y) : x ∈ G.senders := by
  obtain ⟨z,rfl,_⟩ := h
  exact (p z).property

theorem chosen_unique_tail (h : G.treeChildBinary) (ha : G.chosen p x y)
    (hb : G.chosen p u y) : x = u := by
  obtain ⟨z,rfl,hz⟩ := ha
  obtain ⟨w,rfl,hw⟩ := hb
  have eq : z = w := Subtype.ext (hz.unique_tail hw h)
  rw [eq]

theorem chosen_unique_head (h : G.treeChildBinary) (ha : G.chosen p x y)
    (hb : G.chosen p x v) : y = v := by
  obtain ⟨z,rfl,hz⟩ := ha
  obtain ⟨w,he,hw⟩ := hb
  rw [p.injective (Subtype.ext he)] at hw
  exact hz.unique_head hw h

theorem chosen_in (p : Equiv.Perm ↥G.senders) (y : G.Vertex) :
    (∃ x, G.chosen p x y) ↔ (∃ x, G.bypass x y) := by
  constructor
  · rintro ⟨_,x,_,h⟩
    exact ⟨x.val,h⟩
  · rintro ⟨x,h⟩
    let z : ↥G.senders := ⟨x,mem_senders.mpr ⟨y,h⟩⟩
    exact ⟨_,z,rfl,h⟩

theorem chosen_out (p : Equiv.Perm ↥G.senders) (x : G.Vertex) :
    (∃ y, G.chosen p x y) ↔ (∃ y, G.bypass x y) := by
  constructor
  · rintro ⟨_,h⟩
    exact mem_senders.mp h.from_sender
  · intro hx
    let z : ↥G.senders := ⟨x,mem_senders.mpr hx⟩
    obtain ⟨u,hu⟩ := p.surjective z
    obtain ⟨v,hv⟩ := mem_senders.mp u.property
    exact ⟨v,u,congrArg Subtype.val hu,hv⟩

theorem split_arc (h : G.Valid) (u v : G.Vertex) :
    G.arc u v = true ↔ G.cover u v ∨ G.bypass u v := by
  exact ⟨fun hh => or_iff_not_imp_left.mpr fun hc => ⟨hh,hc⟩,fun he =>
    he.elim (fun c => c.arc h) And.left⟩

theorem routed_arc : (G.reroute p).arc u v = true ↔ G.cover u v ∨ G.chosen p u v := by simp

theorem new_in (h : G.treeChildBinary) (ha : G.accepts p) (v : G.Vertex) :
    (G.reroute p).inDegree v = G.inDegree v := by
  unfold inDegree
  rw [partition_count _ (fun x => G.cover x v) (fun x => G.chosen p x v)
    (fun _ => routed_arc) (fun _ hc hr => (hr.allowed ha).2.2.1 hc)
    (fun _ _ => chosen_unique_tail h),
    partition_count _ (fun x => G.cover x v) (fun x => G.bypass x v)
      (fun _ => split_arc h.valid _ _) (fun _ hc hr => hr.2 hc)
      (fun _ _ hi hj => hi.unique_tail hj h)]
  simp only [chosen_in]

theorem new_out (h : G.treeChildBinary) (ha : G.accepts p) (u : G.Vertex) :
    (G.reroute p).outDegree u = G.outDegree u := by
  unfold outDegree
  rw [partition_count _ (G.cover u) (G.chosen p u) (fun _ => routed_arc)
    (fun _ hc hr => (hr.allowed ha).2.2.1 hc) (fun _ _ => chosen_unique_head h),
    partition_count _ (G.cover u) (G.bypass u) (split_arc h.valid u)
      (fun _ hc hr => hr.2 hc) (fun _ _ hi hj => hi.unique_head hj h)]
  simp only [chosen_out]

theorem new_forward (ha : G.accepts p) (he : (G.reroute p).arc u v = true) :
    G.reaches u v ∧ u ≠ v := by
  rcases routed_arc.mp he with hh | hh
  · exact ⟨hh.1,hh.2.1⟩
  · exact ⟨(hh.allowed ha).1,(hh.allowed ha).2.1⟩

theorem new_reach (h : G.Valid) (ha : G.accepts p) (u v : G.Vertex) :
    (G.reroute p).reaches u v ↔ G.reaches u v := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨post,rfl⟩ := List.head?_eq_some_iff.mp hr.1
    induction post generalizing u with
    | nil =>
      have he : u = v := Option.some.inj hr.2.1
      rw [he]
      exact reaches_self _
    | cons x r ih =>
      obtain ⟨a,b⟩ := List.isChain_cons_cons.mp hr.chain
      exact reaches_trans (new_forward ha a).1
        (ih x ⟨rfl,hr.2.1,(chain_iff _).mp b⟩)
  · intro hr
    induction v using WellFounded.induction (measure (fun x => (G.anc x).card)).wf with
    | h v ih =>
      by_cases e : u = v
      · rw [e];exact reaches_self _
      obtain ⟨x,hx,hc⟩ := exists_cover h hr e
      exact reaches_trans (ih x (anc_lt h hc.1 hc.2.1) hx) (edge_reaches (routed_arc.mpr (Or.inl hc)))

theorem new_valid (h : G.Valid) (ha : G.accepts p) : (G.reroute p).Valid := by
  refine ⟨fun v => (new_reach h ha _ _).mpr (h.1 v),fun x r hp => ?_⟩
  rcases first_edge hp with hh | ⟨w,hw,hr⟩
  · exact hh.2
  · have he := new_forward ha hw
    exact (he.2 (reaches_antisymm h he.1 ((new_reach h ha _ _).mp hr))).elim

theorem new_binary (h : G.treeChildBinary) (ha : G.accepts p) :
    (G.reroute p).treeChildBinary := by
  have hv := new_valid h.valid ha
  refine ⟨hv.1,hv.2,(new_in h ha _).trans h.2.2.1,(new_out h ha _).trans h.2.2.2.1,
    h.2.2.2.2.1,?_,fun i => (new_in h ha _).trans (leaf_in h i),?_,?_⟩
  · intro v
    rw [new_out h ha]
    exact binary_pos h _
  · intro v
    rw [new_in h ha,new_out h ha]
    exact h.2.2.2.2.2.2.2.1 _
  · intro v ho
    obtain ⟨w,hw,hd⟩ := child h _ ((new_out h ha _).symm ▸ ho)
    exact ⟨w,routed_arc.mpr (Or.inl (edge_to_one_cover h.valid hw hd)),(new_in h ha _).trans hd⟩

end Network

end TripartitionFibresChallenge
