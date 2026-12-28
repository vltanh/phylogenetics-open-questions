module

public import ReticulateTargets.Lift

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U P : Network} {a b c x y : ℕ}

lemma Link.build (h : B.Link x H) (ht : B.Part T) (hu : H.Part U)
    (hx : x ∈ T.leaves) : (B.fill x H).Part (T.fill x U) := by
  have k := (h.top_sub ht.below.nodes hx).bottom_sub hu.below.nodes
  refine ⟨⟨by simp [fill,ht.below.1,hu.below.1],?_⟩,k.rooted ht.reach hu.reach,?_⟩
  · rintro ⟨a,b⟩ e
    apply fill_edge.mpr
    rcases fill_edge.mp e with ⟨v,hv,rfl⟩|he
    · exact .inl ⟨_,ht.below.edge hv,by rw [hu.below.1]⟩
    exact .inr (hu.below.edge he)
  rw [k.leaves,h.leaves]
  exact union_subset_union (erase_subset_erase _ ht.leaves) hu.leaves

lemma Link.build_display (h : B.Link x H) (hb : B.Binary) (hh : H.Binary)
    (ht : B.Display T) (hu : H.Display U) (hx : x ∈ T.leaves) :
    (B.fill x H).Display (T.fill x U) := by
  have ht' := ht.binary hb
  have hu' := hu.binary hh
  have k := (h.top_sub ht.nodes hx).bottom_sub hu.nodes
  refine ⟨(k.binary ht' hu').stable,?_⟩
  obtain ⟨_,P,hp,mt⟩ := ht
  obtain ⟨_,Q,hq,mu⟩ := hu
  rw [mt.leaves] at hx
  have j := (h.top_sub hp.below.nodes hx).bottom_sub hq.below.nodes
  exact ⟨_,h.build hp hq hx,j.move (hp.loose hb) hq.reach mt mu⟩

lemma Link.skip (h : B.Link x H) (ht : B.Part T) (hx : x ∉ T.leaves) :
    (B.fill x H).Part T := by
  have he : x ∉ T.nodes := by
    intro hv
    have ho := (mem_leaf.mp h.hole).2
    exact hx (mem_leaf.mpr ⟨hv,Nat.eq_zero_of_le_zero ((ht.below.out_le _).trans ho.le)⟩)
  have hr : B.root ≠ x := fun e => he ((ht.below.1.trans e) ▸ root_mem T)
  refine ⟨⟨ht.below.1.trans (remap_ne hr).symm,?_⟩,ht.reach,?_⟩
  · rintro ⟨a,b⟩ e
    have ne : b ≠ x := fun hb => he (hb ▸ E.right (N := T) e)
    exact fill_edge.mpr (.inl ⟨_,ht.below.edge e,remap_ne ne⟩)
  rw [h.leaves]
  exact fun u hu => mem_union_left _ (mem_erase.mpr ⟨fun e => hx (e ▸ hu),ht.leaves hu⟩)

lemma Link.skip_display (h : B.Link x H) (ht : B.Display T) (hx : x ∉ T.leaves) :
    (B.fill x H).Display T := by
  obtain ⟨hs,P,hp,m⟩ := ht
  rw [m.leaves] at hx
  exact ⟨hs,P,h.skip hp hx,m⟩

def upper (B : Network) (x : ℕ) (H P : Network) : Network :=
  ⟨B.root,B.arcs.filter fun e => P.E e.1 (remap x H.root e.2)⟩

def lower (H P : Network) : Network := ⟨H.root,H.arcs ∩ P.arcs⟩

lemma upper_edge : (B.upper x H P).E a b ↔
    B.E a b ∧ P.E a (remap x H.root b) := mem_filter

lemma lower_edge : (H.lower P).E a b ↔ H.E a b ∧ P.E a b := mem_inter

lemma upper_below (B : Network) (x : ℕ) (H P : Network) :
    (B.upper x H P).Below B := ⟨rfl,filter_subset _ _⟩

lemma lower_below (H P : Network) : (H.lower P).Below H := ⟨rfl,inter_subset_left⟩

lemma cut_eq (h : P.Below (B.fill x H)) : P = (B.upper x H P).fill x (H.lower P) := by
  refine edge_ext h.1 ?_
  intro a b
  rw [fill_edge,lower_edge]
  constructor
  · intro e
    rcases fill_edge.mp (h.edge e) with ⟨z,hz,rfl⟩|ee
    · exact .inl ⟨z,upper_edge.mpr ⟨hz,e⟩,rfl⟩
    exact .inr ⟨ee,e⟩
  rintro (⟨v,ev,rfl⟩|⟨_,e⟩)
  · exact (upper_edge.mp ev).2
  exact e

lemma Link.upper_node (_h : B.Link x H) (hp : (B.fill x H).Part P)
    (hv : a ∈ (B.upper x H P).nodes) (ne : a ≠ x) : a ∈ P.nodes := by
  rcases mem_nodes.mp hv with hr|⟨w,hw⟩|⟨w,hw⟩
  · change a = B.root at hr
    subst a
    have e : P.root = B.root := hp.below.1.trans (remap_ne ne)
    exact e ▸ root_mem P
  · exact (upper_edge.mp hw).2.left
  have e := (upper_edge.mp hw).2
  rw [remap_ne ne] at e
  exact e.right

lemma Link.upper_rooted (h : B.Link x H) (hb : B.Binary) (hp : (B.fill x H).Part P) :
    (B.upper x H P).Rooted := by
  apply ((upper_below _ _ _ _).clean hb.clean).rooted
  intro v hv ne
  by_cases e : v = x
  · subst v
    rcases mem_nodes.mp hv with hr|⟨w,hw⟩|⟨w,hw⟩
    · contradiction
    · exact (h.not_tail (upper_edge.mp hw).1 rfl).elim
    exact ⟨w,hw⟩
  have hn := (upper_below _ _ _ _).nodes hv
  have notRoot : v ≠ P.root := by
    rw [hp.below.1]
    change v ≠ remap x H.root B.root
    by_cases i : B.root = x
    · rw [i,remap_same]; exact (h.outside hn e).symm
    rw [remap_ne i]; exact ne
  obtain ⟨u,hu⟩ := hp.reach.parent (h.upper_node hp hv e) notRoot
  exact ⟨u,upper_edge.mpr ⟨(h.top_edge (h.above hn e) (hp.below.edge hu)).1,
    by rw [remap_ne e];exact hu⟩⟩

lemma Link.upper_part (h : B.Link x H) (hb : B.Binary) (hp : (B.fill x H).Part P) :
    B.Part (B.upper x H P) := by
  have sub := upper_below B x H P
  refine ⟨sub,h.upper_rooted hb hp,?_⟩
  intro v hv
  by_cases e : v = x
  · exact e.symm ▸ h.hole
  obtain ⟨hn,ho⟩ := mem_leaf.mp hv
  have hne := h.above (sub.nodes hn) e
  have hv' : v ∈ P.leaves := by
    refine mem_leaf.mpr ⟨h.upper_node hp hn e,outdeg_zero.mpr ?_⟩
    intro w hw
    rcases fill_edge.mp (hp.below.edge hw) with ⟨z,hz,rfl⟩|he
    · exact outdeg_zero.mp ho _ (upper_edge.mpr ⟨hz,hw⟩)
    exact hne he.left
  have k := hp.leaves hv'
  rw [h.leaves,mem_union,mem_erase] at k
  exact k.elim And.right (fun f => (hne (mem_leaf.mp f).1).elim)

lemma Link.lower_rooted (h : B.Link x H) (hh : H.Binary) (hp : (B.fill x H).Part P) :
    (H.lower P).Rooted := by
  apply ((lower_below _ _).clean hh.clean).rooted
  intro v hv ne
  have hn := (lower_below _ _).nodes hv
  have notRoot : v ≠ P.root := by
    rw [hp.below.1]
    change v ≠ remap x H.root B.root
    by_cases i : B.root = x
    · rw [i,remap_same]; exact ne
    rw [remap_ne i]
    exact fun e => h.above (root_mem _) i (e ▸ hn)
  have hv' : v ∈ P.nodes := by
    rcases mem_nodes.mp hv with hr|⟨w,hw⟩|⟨w,hw⟩
    · contradiction
    · exact (lower_edge.mp hw).2.left
    exact (lower_edge.mp hw).2.right
  obtain ⟨u,hu⟩ := hp.reach.parent hv' notRoot
  have he := mem_parents.mpr (hp.below.edge hu)
  rw [h.bottom_col hn ne] at he
  exact ⟨u,lower_edge.mpr ⟨mem_parents.mp he,hu⟩⟩

end
end Network
end ReticulateTargets
