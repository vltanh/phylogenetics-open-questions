module

public import NearStack.Switch

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

def Avoid (N : Network) (g x : ℤ) : Prop :=
  N.root ≠ g ∧ x ≠ g ∧ ReflTransGen (rel (N.arcs.filter fun e => e.1 ≠ g ∧ e.2 ≠ g)) N.root x

lemma strict_tail {A : Finset Arc} (h : ReflTransGen (rel A) x y) (e : rel A y z) :
    TransGen (rel A) x z := by
  induction h generalizing z with
  | refl => exact .single e
  | tail _ ep ih => exact (ih ep).tail e

lemma mem_visible (hN : N.Normal) : x ∈ N.visible g ↔ x ∈ N.leaves ∧ g ∈ N.nodes ∧ ¬ Avoid N g x := by
  simp only [Network.visible,mem_filter]
  constructor
  · rintro ⟨hl,hg,h⟩
    refine ⟨hl,hg,fun ⟨hn,hx,hr⟩ => ?_⟩
    have h' := (h.resolve_left (Ne.symm hn)).resolve_left (Ne.symm hx)
    obtain ⟨p,hp,e⟩ := hr.cases_tail.resolve_left (by
      intro he
      subst x
      exact hn (leaf_last hl (root_reachable hN hg)))
    exact h' (strict_tail hp e)
  · rintro ⟨hx,hg,h⟩
    refine ⟨hx,hg,or_iff_not_imp_left.mpr fun hn => or_iff_not_imp_left.mpr fun hv ht => ?_⟩
    exact h ⟨Ne.symm hn,Ne.symm hv,ht.to_reflTransGen⟩

lemma avoid_next (h : Avoid N g x) (e : rel N.arcs x y) (hy : y ≠ g) :
    Avoid N g y :=
  ⟨h.1,hy,h.2.2.tail (mem_filter.mpr ⟨e,h.2.1,hy⟩)⟩

lemma visible_switch (hN : N.Normal) (ha : N.Switching A) (h : x ∈ N.visible g) :
    ReflTransGen (rel A) g x := by
  obtain ⟨hx,_,hn⟩ := (mem_visible hN).mp h
  by_contra hab
  apply hn
  have H := switch_root hN ha (mem_filter.mp hx).1
  clear hx h hn
  induction H with
  | refl => exact ⟨fun h => hab (h ▸ .refl),fun h => hab (h ▸ .refl),.refl⟩
  | @tail x y _ e ih =>
    exact avoid_next (ih (fun k => hab (k.tail e))) (ha.1 e) (fun h => hab (h ▸ .refl))

lemma avoid_switch (hN : N.Normal) (h : Avoid N g x) :
    ∃ A, N.Switching A ∧ ¬ ReflTransGen (rel A) g x := by
  obtain ⟨A,ha,hp⟩ := switch_choose hN (fun y z => Avoid N g z → Avoid N g y) (by
    intro z hz hn
    by_cases k : Avoid N g z
    · obtain ⟨y,hy,e⟩ := k.2.2.cases_tail.resolve_left hn
      obtain ⟨ey,hy',_⟩ := mem_filter.mp e
      exact ⟨y,ey,fun _ => ⟨k.1,hy',hy⟩⟩
    obtain ⟨y,e⟩ := predecessor hN hz hn
    exact ⟨y,e,fun l => (k l).elim⟩)
  refine ⟨A,ha,fun t => ?_⟩
  induction t with
  | refl => exact h.2.1 rfl
  | tail _ e ih => exact ih (hp _ _ e h)

lemma visible_iff (hN : N.Normal) (hx : x ∈ N.leaves) (hg : g ∈ N.nodes) :
    x ∈ N.visible g ↔ ∀ A, N.Switching A → ReflTransGen (rel A) g x := by
  refine ⟨fun h _ ha => visible_switch hN ha h, fun h => (mem_visible hN).mpr ⟨hx,hg,?_⟩⟩
  intro k
  obtain ⟨A,ha,hn⟩ := avoid_switch hN k
  exact hn (h A ha)

lemma visible_below (hN : N.Normal) (h : x ∈ N.visible g) :
    ReflTransGen (rel N.arcs) g x := by
  obtain ⟨A,ha⟩ := bare_switch hN
  exact reach_lift ha.1 (visible_switch hN ha h)

lemma visible_nonempty (hN : N.Normal) (hg : g ∈ N.nodes) :
    (N.visible g).Nonempty := by
  refine height_induction hN (fun v => (N.visible v).Nonempty) ?_ g hg
  intro v hv ih
  by_cases h : N.outDegree v = 0
  · exact ⟨v,(visible_iff hN (mem_filter.mpr ⟨hv,h⟩) hv).mpr (fun _ _ => .refl)⟩
  obtain ⟨w,e,hw⟩ := hN.2.2.2.2.1 v hv h
  obtain ⟨x,hx⟩ := ih w e
  exact ⟨x,(visible_iff hN ((mem_visible hN).mp hx).1 hv).mpr fun _ ha =>
    (ReflTransGen.single (switch_keep ha e hw)).trans (visible_switch hN ha hx)⟩

end NearStackProof
