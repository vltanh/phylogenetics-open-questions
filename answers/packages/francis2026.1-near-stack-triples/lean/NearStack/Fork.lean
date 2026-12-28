module

public import NearStack.Eligible

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

lemma incomparable_parents (hN : N.Normal) (e : rel N.arcs p r)
    (f : rel N.arcs g r) (hne : p ≠ g) : ¬ ReflTransGen (rel N.arcs) g p := by
  intro h
  have k : ∀ u, ReflTransGen (rel N.arcs) g u → ReflTransGen (rel N.arcs) u p →
      ReflTransGen (rel (N.arcs.erase (g,r))) g u := by
    intro u hu
    induction hu with
    | refl => exact fun _ => .refl
    | @tail x y _ ey ih =>
      intro hy
      refine (ih ((ReflTransGen.single ey).trans hy)).tail (mem_erase.mpr ⟨?_,ey⟩)
      intro eq
      have h' : y = r := congrArg Prod.snd eq
      exact no_cycle hN e (h' ▸ hy)
  exact hN.2.2.2.2.2 _ f (strict_tail (k p h .refl) (mem_erase.mpr ⟨by simp [hne],e⟩))

lemma retic_out (hN : N.Normal) (h : r ∈ N.retics) : N.outDegree r = 1 := by
  obtain ⟨hr,h2⟩ := mem_filter.mp h
  have hn : r ≠ N.root := by rintro rfl; have := hN.1; omega
  have := hN.2.2.2.1 _ hr hn
  omega

lemma retic_not_leaf (hN : N.Normal) (h : r ∈ N.retics) (hx : x ∈ N.leaves) : x ≠ r := by
  rintro rfl
  have := retic_out hN h
  have := (mem_filter.mp hx).2
  omega

lemma child_eq (h : N.outDegree u = 1) (e : rel N.arcs u x) (f : rel N.arcs u y) :
    x = y := by
  obtain ⟨z,hz⟩ := card_eq_one.mp h
  have a : (u,x) ∈ N.arcs.filter fun e => e.1 = u := mem_filter.mpr ⟨e,rfl⟩
  have b : (u,y) ∈ N.arcs.filter fun e => e.1 = u := mem_filter.mpr ⟨f,rfl⟩
  rw [hz,mem_singleton] at a b
  exact congrArg Prod.snd (a.trans b.symm)

structure Fork (N : Network) (a b p r g : ℤ) : Prop where
  ne : a ≠ b
  left : a ∈ N.leaves
  right : b ∈ N.leaves
  ret : r ∈ N.retics
  pa : rel N.arcs p a
  rb : rel N.arcs r b
  pr : rel N.arcs p r
  gr : rel N.arcs g r
  sep : p ≠ g

lemma make_fork (h : N.OtherParent a b g) : ∃ p r, Fork N a b p r g := by
  obtain ⟨hn,ha,hb,p,r,hr,e,f,t,u,hg⟩ := h
  exact ⟨p,r,hn,ha,hb,hr,e,f,t,u,hg⟩

namespace Fork
variable (k : Fork N a b p r g) (hN : N.Normal)
include k hN

lemma leaf_a (ha : N.Switching A) : rel A p a :=
  switch_keep ha k.pa (leaf_in hN k.left (head_nonroot hN k.pa))

lemma leaf_b (ha : N.Switching A) : rel A r b :=
  switch_keep ha k.rb (leaf_in hN k.right (head_nonroot hN k.rb))

lemma choose (ha : N.Switching A) : rel A p r ∨ rel A g r := by
  obtain ⟨u,_,e⟩ := (switch_root hN ha (head_node k.pr)).cases_tail.resolve_left
    (head_nonroot hN k.pr)
  rcases binary_parents (mem_filter.mp k.ret).2 k.pr k.gr k.sep (ha.1 e) with h|h
  · exact Or.inl (h ▸ e)
  exact Or.inr (h ▸ e)

lemma only_b (h : ReflTransGen (rel N.arcs) r x) (hx : x ≠ r) : x = b := by
  obtain ⟨y,e,t⟩ := h.cases_head.resolve_left hx.symm
  have h' := child_eq (retic_out hN k.ret) e k.rb
  exact (leaf_last k.right (h' ▸ t)).symm

lemma below_p (h : ReflTransGen (rel N.arcs) p x) (hx : x ∈ N.leaves) : x = a ∨ x = b := by
  have h' : N.outDegree p = 2 := by
    by_cases hp : p = N.root
    · rcases hN.2.1 with h|h
      · exact hp ▸ h
      have hv := head_node k.pr
      rw [h,mem_singleton] at hv
      exact (head_nonroot hN k.pr hv).elim
    have hn := retic_not_leaf hN k.ret k.left
    have h0 := out_pos k.pa
    have h1 : N.outDegree p ≠ 1 := fun x => hn (child_eq x k.pa k.pr)
    have := hN.2.2.2.1 _ (tail_node k.pa) hp
    omega
  obtain ⟨y,e,t⟩ := h.cases_head.resolve_left (fun he => no_leaf_edge (he.symm ▸ hx) k.pa)
  rcases binary_children h' k.pa k.pr (retic_not_leaf hN k.ret k.left) e with he|he
  · exact Or.inl (leaf_last k.left (he ▸ t)).symm
  exact Or.inr (k.only_b hN (he ▸ t) (retic_not_leaf hN k.ret hx))

lemma not_a : ¬ ReflTransGen (rel N.arcs) g a := by
  intro h
  obtain ⟨y,t,e⟩ := h.cases_tail.resolve_left (fun ha => no_leaf_edge (ha ▸ k.left) k.gr)
  have he := parent_eq (leaf_in hN k.left (head_nonroot hN k.pa)) e k.pa
  exact incomparable_parents hN k.pr k.gr k.sep (he ▸ t)

lemma a_out : a ∉ N.visible g := fun h => k.not_a hN (visible_below hN h)

lemma b_out : b ∉ N.visible g := by
  intro h
  obtain ⟨A,ha⟩ := bare_switch hN
  obtain ⟨B,hb,e,_⟩ := switch_at hN ha k.pr
  have h1 := step_back hN hb (k.leaf_b hN hb) (visible_switch hN hb h)
    (fun h => no_leaf_edge (h.symm ▸ k.right) k.gr)
  have h2 := step_back hN hb e h1 (fun h => no_cycle hN k.gr (h ▸ .refl))
  exact incomparable_parents hN k.pr k.gr k.sep (reach_lift hb.1 h2)

lemma preserve (ha : N.Switching A) (ht : ∀ u v, v ≠ r → (rel B u v ↔ rel A u v))
    (h : ReflTransGen (rel A) v x) (hx : x ∈ N.leaves) (hn : x ≠ b) :
    ReflTransGen (rel B) v x := by
  have aux : ∀ y, ReflTransGen (rel A) v y → ReflTransGen (rel A) y x →
      ReflTransGen (rel B) v y := by
    intro y hy
    induction hy with
    | refl => exact fun _ => .refl
    | @tail u w _ e ih =>
      intro t
      have hw : w ≠ r := by
        rintro rfl
        exact hn (k.only_b hN (reach_lift ha.1 t) (retic_not_leaf hN k.ret hx))
      exact (ih ((ReflTransGen.single e).trans t)).tail ((ht u w hw).mpr e)
  exact aux x h .refl

lemma back (ha : N.Switching A) (e : rel A u r) (h : ReflTransGen (rel A) v b)
    (t : ReflTransGen (rel A) v x) (hx : x ∈ N.leaves) (hn : x ≠ b) :
    ReflTransGen (rel A) v u := by
  have hv : v ≠ b := fun h => hn (leaf_last k.right (h ▸ reach_lift ha.1 t)).symm
  have hw : v ≠ r := fun h => hn (k.only_b hN (h ▸ reach_lift ha.1 t)
    (retic_not_leaf hN k.ret hx))
  exact step_back hN ha e (step_back hN ha (k.leaf_b hN ha) h hv) hw

end Fork

end NearStackProof
