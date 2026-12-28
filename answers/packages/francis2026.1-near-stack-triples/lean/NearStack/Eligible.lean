module

public import NearStack.Visible

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

lemma step_back (hN : N.Normal) (ha : N.Switching A) (e : rel A p x)
    (h : ReflTransGen (rel A) v x) (hn : v ≠ x) : ReflTransGen (rel A) v p := by
  obtain ⟨q,hq,eq⟩ := h.cases_tail.resolve_left (Ne.symm hn)
  exact switch_parent hN ha eq e ▸ hq

lemma incomparable_children (hN : N.Normal) (ha : N.Switching A)
    (e : rel A p x) (f : rel A p y) (hne : x ≠ y) :
    ¬ ReflTransGen (rel A) x y := fun h =>
  no_cycle hN (ha.1 e) (reach_lift ha.1 (step_back hN ha f h hne))

lemma split_lca (hN : N.Normal) (ha : N.Switching A)
    (e : rel A p x) (f : rel A p y) (hne : x ≠ y)
    (hi : ReflTransGen (rel A) x a) (hj : ReflTransGen (rel A) y b)
    (hv : ReflTransGen (rel A) v a) (hw : ReflTransGen (rel A) v b) :
    ReflTransGen (rel A) v p := by
  by_contra hn
  have bound : ∀ u z, rel A p u → ReflTransGen (rel A) u z →
      ReflTransGen (rel A) v z → ReflTransGen (rel A) u v := by
    intro u z eu hu hv
    rcases common_end hN ha hu hv with h|h
    · exact h
    by_cases h' : v = u
    · exact h' ▸ .refl
    exact (hn (step_back hN ha eu h h')).elim
  rcases common_end hN ha (bound x a e hi hv) (bound y b f hj hw) with h|h
  · exact incomparable_children hN ha e f hne h
  exact incomparable_children hN ha f e hne.symm h

lemma vis_leaf (hN : N.Normal) (h : x ∈ N.visible v) : x ∈ N.leaves :=
  ((mem_visible hN).mp h).1

lemma below_leaf (hN : N.Normal) (h : x ∈ N.visible v) (hv : v ∈ N.leaves) : v = x :=
  leaf_last hv (visible_below hN h)

lemma indegree_node (h : N.inDegree v = 1) : v ∈ N.nodes := by
  obtain ⟨⟨u,w⟩,hu⟩ := card_pos.mp (show 0 < (N.arcs.filter fun e => e.2 = v).card from
    show 0 < N.inDegree v by omega)
  obtain ⟨e,rfl : w = v⟩ := mem_filter.mp hu
  exact head_node e

lemma no_retic_one (hN : N.Normal) (h : ¬ N.ReticChild p) (e : rel N.arcs p v) :
    N.inDegree v = 1 := by
  rcases hN.2.2.2.1 v (head_node e) (head_nonroot hN e) with hv|hv
  · exact hv.1
  exact (h ⟨v,mem_filter.mpr ⟨head_node e,hv.1⟩,e⟩).elim

lemma child_visible (hN : N.Normal) (e : rel N.arcs p v) (hv : N.inDegree v = 1) :
    N.visible v ⊆ N.visible p := by
  intro x hx
  exact (visible_iff hN (vis_leaf hN hx) (tail_node e)).mpr fun _ ha =>
    (ReflTransGen.single (switch_keep ha e hv)).trans (visible_switch hN ha hx)

lemma vis_head_below (hN : N.Normal) (ha : N.Switching A)
    (hv : N.inDegree v = 1) (hvchild : ¬ N.ReticChild v) (_hw : w ∈ N.nodes)
    (h : N.visible v ⊆ N.visible w) : ReflTransGen (rel A) w v := by
  have vn := indegree_node hv
  have hn : v ≠ N.root := by rintro rfl; have := hN.1; omega
  have ho : N.outDegree v = 0 ∨ N.outDegree v = 2 := by
    exact ((hN.2.2.2.1 _ vn hn).resolve_right (by omega)).2
  rcases ho with h0|h2
  · exact visible_switch hN ha (h ((visible_iff hN (mem_filter.mpr ⟨vn,h0⟩) vn).mpr
      fun _ _ => .refl))
  obtain ⟨⟨v₁,x⟩,⟨v₂,y⟩,hne,hh⟩ := card_eq_two.mp h2
  have he : (v₁,x) ∈ N.arcs.filter fun e => e.1 = v := by rw [hh]; simp
  have hf : (v₂,y) ∈ N.arcs.filter fun e => e.1 = v := by rw [hh]; simp
  obtain ⟨e,rfl : v₁ = v⟩ := mem_filter.mp he
  obtain ⟨f,rfl : v₂ = v₁⟩ := mem_filter.mp hf
  obtain ⟨a,ha'⟩ := visible_nonempty hN (head_node e)
  obtain ⟨b,hb'⟩ := visible_nonempty hN (head_node f)
  have h1 := no_retic_one hN hvchild e
  have h2 := no_retic_one hN hvchild f
  exact split_lca hN ha (switch_keep ha e h1) (switch_keep ha f h2)
    (by simpa using hne) (visible_switch hN ha ha') (visible_switch hN ha hb')
    (visible_switch hN ha (h (child_visible hN e h1 ha')))
    (visible_switch hN ha (h (child_visible hN f h2 hb')))

lemma antisymm_reach (hN : N.Normal) (hu : ReflTransGen (rel N.arcs) u v)
    (hv : ReflTransGen (rel N.arcs) v u) : u = v := by
  rcases hu.cases_head with h|⟨x,e,t⟩
  · exact h
  exact (no_cycle hN e (t.trans hv)).elim

/-- Inclusion of visible leaf sets reflects ancestry of eligible heads. -/
theorem eligible_head_order (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hvchild : ¬ N.ReticChild v)
    (hvisible : N.visible v ⊆ N.visible w) :
    ∀ A, N.Switching A → ReflTransGen (rel A) w v := by
  intro A ha
  obtain ⟨x,hx⟩ := visible_nonempty hN (indegree_node hv)
  exact vis_head_below hN ha hv hvchild ((mem_visible hN).mp (hvisible hx)).2.1 hvisible

/-- The local combinatorial uniqueness used for the second attachment edge. -/
theorem eligible_head_unique (N : Network) (hN : N.Normal) (v w : ℤ)
    (hv : N.inDegree v = 1) (hw : N.inDegree w = 1)
    (hvchild : ¬ N.ReticChild v) (hwchild : ¬ N.ReticChild w)
    (hvisible : N.visible v = N.visible w) (_hnonempty : (N.visible v).Nonempty) :
    v = w := by
  obtain ⟨A,ha⟩ := bare_switch hN
  exact antisymm_reach hN (reach_lift ha.1 (eligible_head_order N hN w v hw hwchild
    hvisible.symm.subset A ha)) (reach_lift ha.1 (eligible_head_order N hN v w hv hvchild
    hvisible.subset A ha))

end NearStackProof
