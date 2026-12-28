module

public import NearStack.RecPivot

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

lemma lift_up (hN : N.Normal) (ha : N.Switching A) (h : x ∈ N.visible r)
    (e : rel A p r) (tx : R A v x) (tz : R A v z) (noz : ¬ R N.arcs r z) :
    R A v p := by
  rcases common_end hN ha tx (visible_switch hN ha h) with t|t
  · exact step_back hN ha e t (fun he => noz (he ▸ reach_lift ha.1 tz))
  exact (noz (reach_lift ha.1 (t.trans tz))).elim

namespace Pivot
variable (k : Pivot N r p q) (hN : N.Normal)
include k hN

lemma forbidden (hb : b ∈ N.visible r) (na : ¬ R N.arcs r a)
    (nc : ¬ R N.arcs r c) (no : ¬ Pair N a c b) (hy : y ∈ N.visible p) :
    ¬ Pair N a c y := by
  rintro ⟨A,ha,v,va,vc,vy⟩
  obtain ⟨B,hB,e,h⟩ := switch_at hN ha k.fst
  have f := Change.fixed h ha hB
  have ka := (f _ _ na).mp va
  have kc := (f _ _ nc).mp vc
  have vp := lift_up hN hB hb e (force no hB ka kc) ka na
  exact vy ((f _ _ (k.outside hN hy)).mpr (vp.trans (visible_switch hN hB hy)))

lemma handoff (hb : b ∈ N.visible r) (na : ¬ R N.arcs r a)
    (hy : y ∈ N.visible p) (hu : u ∈ N.visible q) (ok : Pair N a b y) :
    Pair N a u y := by
  obtain ⟨A,ha,v,va,vb,vy⟩ := ok
  rcases k.choice ha hN with e|e
  · exact (vy ((lift_up hN ha hb e vb va na).trans (visible_switch hN ha hy))).elim
  exact ⟨A,ha,v,va,(lift_up hN ha hb e vb va na).trans (visible_switch hN ha hu),vy⟩

lemma junction {S : ℤ → Prop}
    (hb : b ∈ N.visible r) (hl : a ∈ N.leaves) (hr : c ∈ N.leaves) (ne : a ≠ c)
    (na : ¬ R N.arcs r a) (nc : ¬ R N.arcs r c) (no : ¬ Pair N a c b)
    (bound : ∀ y ∈ N.visible p, ∀ u ∈ N.visible q, ¬ Pair N y u a ∧ ¬ Pair N y u c)
    (ok : ∀ y ∈ N.leaves, ¬ S y → y ≠ b → Pair N a b y) :
    (∀ y ∈ N.visible p, S y) ∨ (∀ y ∈ N.visible q, S y) := by
  by_contra! h
  obtain ⟨⟨y,hy,sy⟩,u,hu,su⟩ := h
  have yb : y ≠ b := fun he => k.outside hN hy (he ▸ visible_below hN hb)
  have ub : u ≠ b := fun he => k.swap.outside hN hu (he ▸ visible_below hN hb)
  obtain ⟨f,g⟩ := bound y hy u hu
  have h4 : Four N a c y u :=
    ⟨hl,hr,vis_leaf hN hy,vis_leaf hN hu,ne,k.forbidden hN hb na nc no hy,
      k.swap.forbidden hN hb na nc no hu,f,g⟩
  exact quartet_rigidity N hN a c y u h4
    (k.swap.handoff hN hb na hu hy (ok u (vis_leaf hN hu) su ub))
    (k.handoff hN hb na hy hu (ok y (vis_leaf hN hy) sy yb))

end Pivot

end Recognition
end NearStackProof
