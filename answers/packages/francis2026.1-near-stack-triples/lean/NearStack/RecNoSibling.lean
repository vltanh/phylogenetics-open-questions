module

public import NearStack.RecFrame

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

namespace Sibling
variable (s : Sibling N b p r t) (hN : N.Normal)
include s hN

lemma space (hs : N.NoNearSiblings) (e : rel N.arcs g p)
    (h : g ∉ N.retics) : ∃ y ∈ N.leaves, ¬ R N.arcs p y ∧ y ∈ N.visible g := by
  obtain ⟨w,f,ne⟩ := second_child e (tree_out hN e h)
  have i : N.inDegree w = 1 := by
    rcases hN.2.2.2.1 _ (head_node f) (head_nonroot hN f) with hi|hi
    · exact hi.1
    have wr : w ∈ N.retics := mem_filter.mpr ⟨head_node f,hi.1⟩
    obtain ⟨q,k⟩ := pivot_from wr f
    have d : w ≠ r := by
      intro he
      subst w
      rcases binary_parents (mem_filter.mp s.pivot.ret).2 s.pivot.fst s.pivot.snd
        s.pivot.ne f with eq|eq
      · exact no_cycle hN e (eq ▸ .refl)
      exact s.pivot.swap.sep hN (eq ▸ ReflTransGen.single e)
    exact (hs g p w r d (k.top hN).1 (k.top hN).2 (s.pivot.top hN).1
      (s.pivot.top hN).2 wr s.pivot.ret f e s.pivot.fst).elim
  obtain ⟨y,hy⟩ := visible_nonempty hN (head_node f)
  refine ⟨y,vis_leaf hN hy,?_,child_visible hN f i hy⟩
  intro py
  obtain ⟨A,ha⟩ := bare_switch hN
  obtain ⟨B,hb,ep,_,all⟩ := cone hN ha e
  exact split_away hN hb (switch_keep hb f i) ep ne (all y py) (visible_switch hN hb hy)

lemma blocks (e : rel N.arcs g p) (hy : y ∈ N.visible g) (xl : x ∈ N.leaves)
    (xb : x ≠ b) (nx : ¬ R N.arcs r x) : ¬ Pair N b x y := by
  rintro ⟨A,ha,v,vb,vx,vy⟩
  have vp := leaf_alone hN ha s.leaf (s.leaf_edge hN ha) vb vx xb
  have ng : v ≠ p := fun h => nx (s.forked hN ha (h ▸ vx) xl xb |> reach_lift ha.1)
  have vg := step_back hN ha (switch_keep ha e (s.pivot.top hN).1) vp ng
  exact vy (vg.trans (visible_switch hN ha hy))

lemma outside_top (e : rel N.arcs g p) (hg : g ∈ N.retics) (xl : x ∈ N.leaves)
    (xb : x ≠ b) (nx : ¬ R N.arcs r x) : ¬ R N.arcs g x := by
  intro h
  obtain ⟨w,f,k⟩ := h.cases_head.resolve_left (retic_not_leaf hN hg xl).symm
  exact nx (s.under hN (child_eq (retic_out hN hg) f e ▸ k) xl xb)

lemma stack_exterior (e : rel N.arcs g p) (k : Pivot N g i j) (hy : y ∈ N.visible i) :
    ¬ R N.arcs r y := fun h =>
  k.outside hN hy (((ReflTransGen.single e).tail s.pivot.fst).trans h)

lemma stack_loose (hs : N.NoNearSiblings) (e : rel N.arcs g p) (k : Pivot N g i j) :
    ∃ y ∈ N.visible i, y ∉ N.visible t := by
  exact k.loose hN hs ⟨r,s.pivot.ret,s.pivot.snd⟩ (fun h =>
    s.pivot.swap.sep hN ((h.tail k.fst).tail e))

lemma impossible (hs : N.NoNearSiblings) (h : Test N a b W c) : False := by
  obtain ⟨z,c,f⟩ := s.frame hN h
  have ip := (s.pivot.top hN).1
  have pn : p ≠ N.root := by rintro rfl; have := hN.1; omega
  obtain ⟨g,e⟩ := predecessor hN (tail_node s.arc) pn
  have zt := f.marker
  have zl := vis_leaf hN zt
  have zb := s.remote hN zt
  have nz := s.pivot.swap.outside hN zt
  have nc : ¬ R N.arcs r c := fun k => f.far ((ReflTransGen.single s.pivot.snd).trans k)
  by_cases hg : g ∈ N.retics
  · obtain ⟨i,j,k⟩ := pivot_of hg
    have hb := child_visible hN e ip (s.primary hN)
    have sep : z ≠ c := fun eq => f.far (eq ▸ visible_below hN zt)
    have bound : ∀ y ∈ N.visible i, ∀ u ∈ N.visible j,
        ¬ Pair N y u z ∧ ¬ Pair N y u c := by
      intro y hy u hu
      exact f.bound _ (vis_leaf hN hy) _ (vis_leaf hN hu)
        (s.stack_exterior hN e k hy) (s.stack_exterior hN e k.swap hu)
        (fun eq => k.outside hN hy (eq ▸ visible_below hN hb))
        (fun eq => k.swap.outside hN hu (eq ▸ visible_below hN hb))
        (k.span hN hy hu hb)
    have ok : ∀ y ∈ N.leaves, ¬ (y ∈ N.visible t ∨ R N.arcs r y) → y ≠ b →
        Pair N z b y := by
      intro y yl n yb
      exact (f.front y yl yb (fun t => n (.inr t)) (fun t => n (.inl t))).swap
    have h1 := k.junction (S := fun y => y ∈ N.visible t ∨ R N.arcs r y)
      hN hb zl f.leaf sep (s.outside_top hN e hg zl zb nz)
      (s.outside_top hN e hg f.leaf f.distinct nc)
      (fun h => f.separate h.swap) bound ok
    rcases h1 with a1|a2
    · obtain ⟨y,hy,yt⟩ := s.stack_loose hN hs e k
      exact s.stack_exterior hN e k hy ((a1 y hy).resolve_left yt)
    obtain ⟨y,hy,yt⟩ := s.stack_loose hN hs e k.swap
    exact s.stack_exterior hN e k.swap hy ((a2 y hy).resolve_left yt)
  obtain ⟨y,yl,ny,gy⟩ := s.space hN hs e hg
  have yb : y ≠ b := fun h => ny (h ▸ ReflTransGen.single s.arc)
  have ry : ¬ R N.arcs r y := fun k => ny ((ReflTransGen.single s.pivot.fst).trans k)
  have yt : y ∉ N.visible t := fun kt =>
    s.blocks hN e gy f.leaf f.distinct nc (f.other _ kt)
  exact s.blocks hN e gy zl zb nz (f.front _ yl yb ry yt)

end Sibling

end Recognition
end NearStackProof
