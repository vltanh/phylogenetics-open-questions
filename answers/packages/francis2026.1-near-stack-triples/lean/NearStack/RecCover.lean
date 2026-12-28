module

public import NearStack.RecSibling

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

namespace Sibling
variable (s : Sibling N b p r t) (hN : N.Normal)
include s hN

lemma from_far (hx : x ∈ N.visible r) (ha : N.Switching A)
    (vx : R A v x) (vy : R A v y) (vb : ¬ R A v b) (ny : ¬ R N.arcs r y) :
    R A v t := by
  rcases s.pivot.choice ha hN with ep|et
  · exact (vb ((lift_up hN ha hx ep vx vy ny).tail (s.leaf_edge hN ha))).elim
  exact lift_up hN ha hx et vx vy ny

lemma switch_far (hx : x ∈ N.visible r) (hz : z ∈ N.visible t)
    (ny : ¬ R N.arcs r y) (h : Pair N y x b) : Pair N y z x := by
  obtain ⟨A,ha,v,vy,vx,vb⟩ := h
  have vt := s.from_far hN hx ha vx vy vb ny
  have vz := vt.trans (visible_switch hN ha hz)
  obtain ⟨B,hb,e,ch⟩ := switch_at hN ha s.pivot.fst
  have f := Change.fixed ch ha hb
  have vy' := (f _ _ ny).mp vy
  refine ⟨B,hb,v,vy',(f _ _ (s.pivot.swap.outside hN hz)).mp vz,?_⟩
  intro vx'
  obtain vp := lift_up hN hb hx e vx' vy' ny
  exact vb ((f _ _ (s.below hN)).mpr (vp.tail (s.leaf_edge hN hb)))

lemma also_far (hx : x ∈ N.visible r) (hz : z ∈ N.visible t)
    (h : Pair N y x b) : Pair N y z b := by
  by_cases dy : R N.arcs r y
  · exact cluster_at hN (tail_node s.pivot.snd) ((ReflTransGen.single s.pivot.snd).trans dy)
      (visible_below hN hz) (s.far hN) s.leaf
  obtain ⟨A,ha,v,vy,vx,vb⟩ := h
  exact ⟨A,ha,v,vy,(s.from_far hN hx ha vx vy vb dy).trans (visible_switch hN ha hz),vb⟩

lemma cover (h : Test N a b W c) (na : ¬ R N.arcs r a) : N.visible r ⊆ W := by
  intro x hx
  by_contra xw
  have hc := h.chosen
  obtain ⟨cl,_,cb⟩ := h.inside _ hc
  have xl := vis_leaf hN hx
  have xb := s.distinct hN hx
  have cn : c ∉ N.visible r := fun m =>
    contain hN m hx (s.below hN) (h.other c hc _ xl xw xb).swap
  obtain ⟨z,hz⟩ := visible_nonempty hN (tail_node s.pivot.snd)
  by_cases za : z = a
  · subst z
    have n := s.spread hN hx h.left h.ne (fun m => na (visible_below hN m))
    exact h.forbid _ hc (s.also_far hN hx hz (h.pullC _ xl xb n)).swap
  have p1 := h.pullA _ xl xb (s.spread hN hx cl cb cn)
  have p2 := s.switch_far hN hx hz na p1
  have p3 := h.moveA _ (vis_leaf hN hz) _ xl (s.remote hN hz) xb p2
  exact s.pivot.span hN (s.primary hN) hz hx p3

lemma covers_iff (h : Test N a b W c) (na : ¬ R N.arcs r a) : W = N.visible r := by
  have hw := s.cover hN h na
  refine Subset.antisymm ?_ hw
  obtain ⟨x,hx⟩ := visible_nonempty hN (head_node s.pivot.fst)
  intro c hc
  by_contra nc
  obtain ⟨cl,_,cb⟩ := h.inside _ hc
  exact h.exclude _ (hw hx) _ hc (s.spread hN hx cl cb nc)

end Sibling

end Recognition
end NearStackProof
