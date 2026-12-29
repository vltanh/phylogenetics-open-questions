module

public import NearStack.RecCone

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset
namespace Recognition

variable {N M : Network} {A B : Finset Arc} {p q r t u v w x y z a b c d g i j : ℤ} {W : Finset ℤ}

structure Pivot (N : Network) (r p q : ℤ) : Prop where
  ret : r ∈ N.retics
  fst : rel N.arcs p r
  snd : rel N.arcs q r
  ne : p ≠ q

lemma pivot_of (er : r ∈ N.retics) : ∃ p q, Pivot N r p q := by
  obtain ⟨p,q,e,f,h⟩ := retic_parents er
  exact ⟨p,q,er,e,f,h⟩

lemma pivot_from (er : r ∈ N.retics) (e : rel N.arcs p r) : ∃ q, Pivot N r p q := by
  obtain ⟨i,j,h⟩ := pivot_of er
  by_cases he : p = i
  · exact ⟨j,he ▸ h⟩
  exact ⟨i,er,e,h.fst,he⟩

namespace Pivot
variable (k : Pivot N r p q) (hN : N.Normal)
include k

lemma swap : Pivot N r q p := ⟨k.ret,k.snd,k.fst,k.ne.symm⟩

lemma choice (ha : N.Switching A) (h0 : N.Normal) : rel A p r ∨ rel A q r := by
  obtain ⟨v,e⟩ := switched_step h0 ha (head_node k.fst) (head_nonroot h0 k.fst)
  rcases binary_parents (mem_filter.mp k.ret).2 k.fst k.snd k.ne (ha.1 e) with t|t
  · exact .inl (t ▸ e)
  exact .inr (t ▸ e)

include hN

lemma sep : ¬ R N.arcs p q := incomparable_parents hN k.snd k.fst k.ne.symm

lemma top : N.inDegree p = 1 ∧ N.outDegree p = 2 :=
  Fork.ordinary_parent hN k.fst k.snd k.ne k.ret

lemma outside (h : y ∈ N.visible p) : ¬ R N.arcs r y := by
  intro hy
  obtain ⟨A,ha⟩ := bare_switch hN
  obtain ⟨B,hb,e,_,t⟩ := cone hN ha k.snd
  rcases common_end hN hb (visible_switch hN hb h) (t y hy) with w|w
  · exact k.sep hN (reach_lift hb.1 (step_back hN hb e w
      (by intro H; exact no_cycle hN k.fst (H ▸ .refl))))
  exact no_cycle hN k.fst (reach_lift hb.1 w)

lemma disjoint (hx : x ∈ N.visible p) (hy : y ∈ N.visible q) : x ≠ y := by
  rintro rfl
  obtain ⟨A,ha⟩ := bare_switch hN
  rcases common_end hN ha (visible_switch hN ha hx) (visible_switch hN ha hy) with f|f
  · exact k.sep hN (reach_lift ha.1 f)
  exact k.swap.sep hN (reach_lift ha.1 f)

lemma bound (hx : x ∈ N.visible p) (hy : y ∈ N.visible q)
    (ha : N.Switching A) (tx : R A v x) (ty : R A v y) : R A v p := by
  rcases common_end hN ha tx (visible_switch hN ha hx) with t|t
  · exact t
  rcases common_end hN ha (t.trans ty) (visible_switch hN ha hy) with f|f
  · exact (k.sep hN (reach_lift ha.1 f)).elim
  exact (k.swap.sep hN (reach_lift ha.1 f)).elim

lemma span (hx : x ∈ N.visible p) (hy : y ∈ N.visible q)
    (hb : b ∈ N.visible r) : ¬ Pair N x y b := by
  rintro ⟨A,ha,v,vx,vy,vb⟩
  apply vb
  have t := visible_switch hN ha hb
  rcases k.choice ha hN with h|h
  · exact ((k.bound hN hx hy ha vx vy).tail h).trans t
  exact ((k.swap.bound hN hy hx ha vy vx).tail h).trans t

lemma side (hs : N.NoNearSiblings) :
    ∃ w, rel N.arcs p w ∧ N.inDegree w = 1 ∧ ¬ N.ReticChild w := by
  obtain ⟨w,e,i,d⟩ := retic_side hN k.fst k.ret
  refine ⟨w,e,i,?_⟩
  rintro ⟨z,hz,ez⟩
  have hw : w ∉ N.retics := fun h => by have := (mem_filter.mp h).2; omega
  have hne : r ≠ z := by
    intro he
    subst z
    rcases binary_parents (mem_filter.mp k.ret).2 k.fst k.snd k.ne ez with u|u
    · exact no_cycle hN e (u.symm ▸ .refl)
    exact k.sep hN (u ▸ ReflTransGen.single e)
  exact hs p w r z hne (k.top hN).1 (k.top hN).2 i (tree_out hN ez hw)
    k.ret hz k.fst e ez

lemma one (hs : N.NoNearSiblings) (hl : a ∈ N.leaves)
    (h : ∀ y ∈ N.visible p, y = a) : rel N.arcs p a := by
  obtain ⟨w,e,i,j⟩ := k.side hN hs
  have hv : N.visible w ⊆ N.visible a := by
    intro y hy
    rw [h y (child_visible hN e i hy)]
    exact (visible_iff hN hl (mem_filter.mp hl).1).mpr (fun _ _ => .refl)
  obtain ⟨A,ha⟩ := bare_switch hN
  have he := leaf_last hl (reach_lift ha.1 (eligible_head_order N hN w a i j hv A ha))
  exact he ▸ e

lemma loose (hs : N.NoNearSiblings) (ht : N.ReticChild t) (hn : ¬ R N.arcs t p) :
    ∃ y ∈ N.visible p, y ∉ N.visible t := by
  by_contra! h
  obtain ⟨w,e,i,j⟩ := k.side hN hs
  obtain ⟨A,ha⟩ := bare_switch hN
  have hv : N.visible w ⊆ N.visible t := fun y hy => h y (child_visible hN e i hy)
  have tv := eligible_head_order N hN w t i j hv A ha
  exact hn (reach_lift ha.1 (step_back hN ha (switch_keep ha e i) tv (fun he => j (he ▸ ht))))

end Pivot

end Recognition
end NearStackProof
