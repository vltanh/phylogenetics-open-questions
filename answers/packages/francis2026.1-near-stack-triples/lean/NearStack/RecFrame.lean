module

public import NearStack.RecCover

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

structure Frame (N : Network) (b r t z c : ℤ) : Prop where
  marker : z ∈ N.visible t
  leaf : c ∈ N.leaves
  distinct : c ≠ b
  far : ¬ R N.arcs t c
  other : ∀ y ∈ N.visible t, Pair N b c y
  front : ∀ y ∈ N.leaves, y ≠ b → ¬ R N.arcs r y → y ∉ N.visible t → Pair N b z y
  separate : ¬ Pair N c z b
  bound : ∀ y ∈ N.leaves, ∀ u ∈ N.leaves, ¬ R N.arcs r y → ¬ R N.arcs r u →
    y ≠ b → u ≠ b → ¬ Pair N y u b → ¬ Pair N y u z ∧ ¬ Pair N y u c

namespace Sibling
variable (s : Sibling N b p r t) (hN : N.Normal)
include s hN

lemma drop_marker (hz : z ∈ N.visible t) (rd : R N.arcs r d)
    (ny : ¬ R N.arcs r y) (nu : ¬ R N.arcs r u) (k : Pair N y u z) : Pair N y u d := by
  obtain ⟨A,ha,v,vy,vu,vz⟩ := k
  obtain ⟨B,hb,e,f,g⟩ := cone hN ha s.pivot.snd
  have vy' := (f _ _ ny).mp vy
  refine ⟨B,hb,v,vy',(f _ _ nu).mp vu,?_⟩
  intro vd
  rcases common_end hN hb vd (g _ rd) with vr|rv
  · have vt := step_back hN hb e vr (fun h => ny (h ▸ reach_lift hb.1 vy'))
    exact vz (((f _ _ (no_cycle hN s.pivot.snd)).mpr vt).trans (visible_switch hN ha hz))
  exact ny (reach_lift hb.1 (rv.trans vy'))

lemma under_marker (hz : z ∈ N.visible t) (rd : R N.arcs r d)
    (yl : y ∈ N.leaves) (ny : ¬ R N.arcs r y) (yt : y ∉ N.visible t) :
    Pair N d z y := by
  obtain ⟨A,ha,t0⟩ := avoid_switch hN
    (show Avoid N t y from by
      by_contra he
      exact yt ((mem_visible hN).mpr ⟨yl,tail_node s.pivot.snd,he⟩))
  obtain ⟨B,hb,e,f,g⟩ := cone hN ha s.pivot.snd
  exact ⟨B,hb,t,(ReflTransGen.single e).trans (g d rd),visible_switch hN hb hz,
    fun h => t0 ((f _ _ ny).mpr h)⟩

lemma off_marker (rd : R N.arcs r d) (n : ¬ Pair N d c b) :
    ¬ R N.arcs t c :=
  fun tc => n (cluster_at hN (tail_node s.pivot.snd)
    ((ReflTransGen.single s.pivot.snd).trans rd) tc (s.far hN) s.leaf)

lemma far_forbidden (hz : z ∈ N.visible t) (rd : R N.arcs r d)
    (n : ¬ Pair N d c b) : ¬ Pair N c z b := by
  rintro ⟨A,ha,v,vc,vz,vb⟩
  have nt := s.off_marker hN rd n
  have nc : ¬ R N.arcs r c := fun rc => nt ((ReflTransGen.single s.pivot.snd).trans rc)
  have vt := (common_end hN ha vz (visible_switch hN ha hz)).resolve_right
    (fun tv => nt (reach_lift ha.1 (tv.trans vc)))
  obtain ⟨B,hb,e,f,g⟩ := cone hN ha s.pivot.snd
  have vt' := (f _ _ (no_cycle hN s.pivot.snd)).mp vt
  exact n ⟨B,hb,v,(vt'.tail e).trans (g _ rd),(f _ _ nc).mp vc,fun h =>
    vb ((f _ _ (s.below hN)).mpr h)⟩

lemma frame (h : Test N a b W c) : ∃ z c, Frame N b r t z c := by
  obtain ⟨z,hz⟩ := visible_nonempty hN (tail_node s.pivot.snd)
  have zl := vis_leaf hN hz
  have zb := s.remote hN hz
  by_cases rd : R N.arcs r a
  · have hc := h.chosen
    obtain ⟨cl,_,cb⟩ := h.inside _ hc
    have n := h.forbid c hc
    refine ⟨z,c,hz,cl,cb,s.off_marker hN rd n,?_,?_,s.far_forbidden hN hz rd n,?_⟩
    · intro y hy
      have yn : y ∉ W := fun yw =>
        s.off_marker hN rd (h.forbid _ yw) (visible_below hN hy)
      exact h.other _ hc _ (vis_leaf hN hy) yn (s.remote hN hy)
    · intro y yl yb ny yt
      exact (h.moveA _ zl _ yl zb yb (s.under_marker hN hz rd yl ny yt))
    · intro y yl u ul ny nu yb ub no
      exact ⟨fun k => no (h.outA _ yl _ ul yb ub (s.drop_marker hN hz rd ny nu k)),
        fun k => no (h.outC _ yl _ ul yb ub k)⟩
  · have eq := s.covers_iff hN h rd
    let x := c
    have xw : x ∈ W := h.chosen
    have hx : x ∈ N.visible r := eq ▸ xw
    have rx := visible_below hN hx
    have n : ¬ Pair N x a b := fun k => h.forbid x xw k.swap
    have na := s.off_marker hN rx n
    refine ⟨z,a,hz,h.left,h.ne,na,?_,?_,s.far_forbidden hN hz rx n,?_⟩
    · intro y hy
      have ya : y ≠ a := fun e => na (e ▸ visible_below hN hy)
      exact (h.all _ (vis_leaf hN hy) ya (s.remote hN hy)).swap
    · intro y yl yb ny yt
      have k := s.under_marker hN hz rx yl ny yt
      rcases h.moveC _ zl _ yl zb yb k with t|⟨w,hw,t⟩
      · exact t
      exact (contain hN hx (eq ▸ hw) (s.pivot.swap.outside hN hz) t).elim
    · intro y yl u ul ny nu yb ub no
      exact ⟨fun k => no (h.outC _ yl _ ul yb ub (s.drop_marker hN hz rx ny nu k)),
        fun k => no (h.outA _ yl _ ul yb ub k)⟩

end Sibling

end Recognition
end NearStackProof
