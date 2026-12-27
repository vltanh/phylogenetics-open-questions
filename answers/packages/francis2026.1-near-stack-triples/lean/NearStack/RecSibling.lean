module

public import NearStack.RecGenuine

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

structure Sibling (N : Network) (b p r t : ℤ) : Prop where
  pivot : Pivot N r p t
  leaf : b ∈ N.leaves
  arc : rel N.arcs p b

lemma sibling_of (hN : N.Normal) (h : Test N a b W c) (e : rel N.arcs p b)
    (hn : p ∉ N.retics) : ∃ r t, Sibling N b p r t := by
  obtain ⟨r,f,ne⟩ := second_child e (tree_out hN e hn)
  have hr : r ∈ N.retics := by
    by_contra n
    have i := ((hN.2.2.2.1 _ (head_node f) (head_nonroot hN f)).resolve_right
      (fun j => n (mem_filter.mpr ⟨head_node f,j.1⟩))).1
    obtain ⟨y,hy⟩ := visible_nonempty hN (head_node f)
    have yb : y ≠ b := by
      rintro rfl
      have t := before_leaf hN h.right e (visible_below hN hy) ne
      exact no_cycle hN f t
    have no (x) (xb : x ≠ b) : ¬ Pair N b x y := by
      rintro ⟨A,ha,v,vb,vx,vy⟩
      have ja := switch_keep ha e (leaf_in hN h.right (head_nonroot hN e))
      have vp := leaf_alone hN ha h.right ja vb vx xb
      exact vy ((vp.tail (switch_keep ha f i)).trans (visible_switch hN ha hy))
    have ay : y = a := by
      by_contra he
      exact no a h.ne (h.all y (vis_leaf hN hy) he yb).swap
    have hc := h.chosen
    have ya : y ∉ W := fun hh => (h.inside _ hh).2.1 ay
    exact no c (h.inside _ hc).2.2 (h.other c hc y (vis_leaf hN hy) ya yb)
  obtain ⟨t,k⟩ := pivot_from hr f
  exact ⟨r,t,k,h.right,e⟩

namespace Sibling

variable (s : Sibling N b p r t) (hN : N.Normal)
include s hN

lemma leaf_edge (ha : N.Switching A) : rel A p b :=
  switch_keep ha s.arc (leaf_in hN s.leaf (head_nonroot hN s.arc))

lemma primary : b ∈ N.visible p :=
  (visible_iff hN s.leaf (tail_node s.arc)).mpr fun _ ha => .single (s.leaf_edge hN ha)

lemma below : ¬ R N.arcs r b := s.pivot.outside hN (s.primary hN)

lemma far : ¬ R N.arcs t b := by
  intro h
  exact s.pivot.swap.sep hN (before_leaf hN s.leaf s.arc h
    (fun e => no_leaf_edge (e.symm ▸ s.leaf) s.pivot.snd))

lemma forked (ha : N.Switching A) (hx : R A p x) (xl : x ∈ N.leaves) (xb : x ≠ b) :
    R A r x := by
  obtain ⟨u,e,h⟩ := hx.cases_head.resolve_left (fun he => no_leaf_edge (he ▸ xl) s.arc)
  have d := retic_not_leaf hN s.pivot.ret s.leaf
  rcases binary_children (s.pivot.top hN).2 s.arc s.pivot.fst d (ha.1 e) with f|f
  · exact (xb (leaf_last s.leaf (f ▸ reach_lift ha.1 h)).symm).elim
  exact f ▸ h

lemma under (hx : R N.arcs p x) (xl : x ∈ N.leaves) (xb : x ≠ b) : R N.arcs r x := by
  obtain ⟨u,e,h⟩ := hx.cases_head.resolve_left (fun he => no_leaf_edge (he ▸ xl) s.arc)
  have d := retic_not_leaf hN s.pivot.ret s.leaf
  rcases binary_children (s.pivot.top hN).2 s.arc s.pivot.fst d e with f|f
  · exact (xb (leaf_last s.leaf (f ▸ h)).symm).elim
  exact f ▸ h

lemma distinct (hx : x ∈ N.visible r) : x ≠ b :=
  fun he => s.below hN (he ▸ visible_below hN hx)

lemma remote (hz : z ∈ N.visible t) : z ≠ b :=
  fun he => s.far hN (he ▸ visible_below hN hz)

lemma spread (hx : x ∈ N.visible r) (hl : c ∈ N.leaves) (cb : c ≠ b)
    (nc : c ∉ N.visible r) : Pair N b x c := by
  obtain ⟨A,ha,k⟩ := avoid_switch hN
    (show Avoid N r c from by
      by_contra hn
      exact nc ((mem_visible hN).mpr ⟨hl,head_node s.pivot.fst,hn⟩))
  obtain ⟨B,hb,e,ch⟩ := switch_at hN ha s.pivot.fst
  refine ⟨B,hb,p,.single (s.leaf_edge hN hb),
    (ReflTransGen.single e).trans (visible_switch hN hb hx),?_⟩
  intro h
  exact k ((Change.below ch hN ha hb _).mpr (s.forked hN hb h hl cb))

omit s in
lemma contain (hx : x ∈ N.visible r) (hw : w ∈ N.visible r)
    (nz : ¬ R N.arcs r z) : ¬ Pair N x z w := by
  rintro ⟨A,ha,v,vx,vz,vw⟩
  rcases common_end hN ha vx (visible_switch hN ha hx) with h|h
  · exact vw (h.trans (visible_switch hN ha hw))
  exact nz (reach_lift ha.1 (h.trans vz))

end Sibling

end Recognition
end NearStackProof
