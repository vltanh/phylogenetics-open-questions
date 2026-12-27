module

public import NearStack.Weak

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

lemma leaf_parent (hN : N.Normal) (ha : a ∈ N.leaves) (hb : b ∈ N.leaves) (hne : a ≠ b) :
    ∃ p, rel N.arcs p a := by
  refine predecessor hN (mem_filter.mp ha).1 ?_
  rintro rfl
  exact hne (leaf_last ha (root_reachable hN (mem_filter.mp hb).1))

lemma tree_out (hN : N.Normal) (e : rel N.arcs p v) (h : p ∉ N.retics) :
    N.outDegree p = 2 := by
  by_cases hr : p = N.root
  · rcases hN.2.1 with t | t
    · exact hr ▸ t
    have hh := head_node e
    rw [t,mem_singleton] at hh
    exact (head_nonroot hN e hh).elim
  rcases hN.2.2.2.1 p (tail_node e) hr with t|t
  · exact t.2.resolve_left (out_pos e).ne'
  exact (h (mem_filter.mpr ⟨tail_node e,t.1⟩)).elim

lemma second_child (e : rel N.arcs p a) (h : N.outDegree p = 2) :
    ∃ d, rel N.arcs p d ∧ d ≠ a := by
  obtain ⟨⟨q,d⟩,ef,hne⟩ := exists_mem_ne (show 1 < (N.arcs.filter fun e => e.1 = p).card
    from show 1 < N.outDegree p by omega) (p,a)
  obtain ⟨ed,rfl : q = p⟩ := mem_filter.mp ef
  exact ⟨d,ed,fun hd => hne (by rw [hd])⟩

lemma leaf_alone (hN : N.Normal) (ha : N.Switching A) (h : a ∈ N.leaves)
    (e : rel A p a) (t : ReflTransGen (rel A) v a) (u : ReflTransGen (rel A) v x)
    (hne : x ≠ a) : ReflTransGen (rel A) v p :=
  step_back hN ha e t (fun he => hne (leaf_last h (he ▸ reach_lift ha.1 u)).symm)

lemma cherry_forbid (hN : N.Normal) (h : N.Cherry a b) (x : ℤ) : ¬ N.HasTriple a x b := by
  obtain ⟨_,hl,hr,p,e,f⟩ := h
  rintro ⟨hax,_,_,_,_,_,A,v,ha,t,u,w⟩
  have ea := switch_keep ha e (leaf_in hN hl (head_nonroot hN e))
  have eb := switch_keep ha f (leaf_in hN hr (head_nonroot hN f))
  exact w ((leaf_alone hN ha hl ea t u hax.symm).tail eb)

lemma twin_other (hN : N.Normal) (hl : a ∈ N.leaves) (hr : b ∈ N.leaves)
    (hne : a ≠ b) (h₁ : ∀ x, ¬ N.HasTriple a x b) (h₂ : ∀ x, ¬ N.HasTriple b x a)
    (ep : rel N.arcs p u) (hn : p ∉ N.retics)
    (avoid : ¬ ReflTransGen (rel N.arcs) u b)
    (forced : ∀ A, N.Switching A → ReflTransGen (rel A) u a) :
    ∃ d, rel N.arcs p d ∧ d ≠ u ∧ b ∈ N.visible d := by
  obtain ⟨d,e,hd⟩ := second_child ep (tree_out hN ep hn)
  obtain ⟨x,hx⟩ := visible_nonempty hN (head_node e)
  obtain ⟨A,ha⟩ := bare_switch hN
  obtain ⟨B,hB,eu,_⟩ := switch_at hN ha ep
  obtain ⟨C,hC,ed,keep⟩ := switch_at hN hB e
  have ep' := (keep p u hd.symm).mpr eu
  have hu := forced C hC
  have ht := visible_switch hN hC hx
  have hw : ¬ ReflTransGen (rel C) d a := by
    intro he
    rcases common_end hN hC he hu with t|t
    · exact incomparable_children hN hC ed ep' hd t
    exact incomparable_children hN hC ep' ed hd.symm t
  have hk : a ≠ x := fun he => hw (he.symm ▸ ht)
  refine ⟨d,e,hd,?_⟩
  by_cases eq : x = b
  · exact eq ▸ hx
  have hp : ReflTransGen (rel C) p b := by
    by_contra he
    exact h₁ x ⟨hk,eq,hne,hl,vis_leaf hN hx,hr,C,p,hC,(ReflTransGen.single ep').trans hu,
      (ReflTransGen.single ed).trans ht,he⟩
  obtain ⟨y,ey,ty⟩ := hp.cases_head.resolve_left (fun h => no_leaf_edge (h.symm ▸ hr) e)
  rcases binary_children (tree_out hN ep hn) ep e hd.symm (hC.1 ey) with hh|hh
  · have hb : ReflTransGen (rel C) u b := hh ▸ ty
    exact (avoid (reach_lift hC.1 hb)).elim
  exact (h₂ x ⟨Ne.symm eq,hk.symm,hne.symm,hr,vis_leaf hN hx,hl,C,d,hC,hh ▸ ty,ht,hw⟩).elim


lemma retic_parents (h : v ∈ N.retics) :
    ∃ p q, rel N.arcs p v ∧ rel N.arcs q v ∧ p ≠ q := by
  obtain ⟨⟨p,x⟩,⟨q,y⟩,hneq,hh⟩ := card_eq_two.mp (mem_filter.mp h).2
  have e : (p,x) ∈ N.arcs.filter fun e => e.2 = v := by rw [hh]; simp
  have f : (q,y) ∈ N.arcs.filter fun e => e.2 = v := by rw [hh]; simp
  obtain ⟨e,hx : x = v⟩ := mem_filter.mp e
  obtain ⟨f,hy : y = v⟩ := mem_filter.mp f
  subst x y
  exact ⟨p,q,e,f,by simpa using hneq⟩

lemma retic_side (hN : N.Normal) (e : rel N.arcs p v) (h : v ∈ N.retics) :
    ∃ w, rel N.arcs p w ∧ N.inDegree w = 1 ∧ w ≠ v := by
  obtain ⟨w,f,i⟩ := hN.2.2.2.2.1 p (tail_node e) (out_pos e).ne'
  refine ⟨w,f,i,?_⟩
  rintro rfl
  have := (mem_filter.mp h).2
  omega

lemma retic_parent_tree (hN : N.Normal) (e : rel N.arcs p v) (h : v ∈ N.retics) :
    p ∉ N.retics := by
  obtain ⟨_,f,_,hne⟩ := retic_side hN e h
  exact fun hp => hne (child_eq (retic_out hN hp) f e)

lemma twin_reach (hN : N.Normal) (hl : a ∈ N.leaves) (hr : b ∈ N.leaves)
    (hne : a ≠ b) (h₁ : ∀ x, ¬ N.HasTriple a x b) (h₂ : ∀ x, ¬ N.HasTriple b x a)
    (ep : rel N.arcs p a) : ReflTransGen (rel N.arcs) p b := by
  by_cases hp : p ∈ N.retics
  · have every : ∀ u, rel N.arcs u p → b ∈ N.visible u := by
      intro u eu
      have hab : ¬ ReflTransGen (rel N.arcs) p b := by
        intro h
        obtain ⟨d,ed,t⟩ := h.cases_head.resolve_left (retic_not_leaf hN hp hr).symm
        exact hne (leaf_last hl (child_eq (retic_out hN hp) ed ep ▸ t))
      obtain ⟨d,e,hd,hb⟩ := twin_other hN hl hr hne h₁ h₂ eu (retic_parent_tree hN eu hp)
        hab (fun _ ha => .single (switch_keep ha ep (leaf_in hN hl (head_nonroot hN ep))))
      obtain ⟨w,ew,hw,h₀⟩ := retic_side hN eu hp
      have h2 := tree_out hN eu (retic_parent_tree hN eu hp)
      have h' := (binary_children h2 eu ew h₀.symm e).resolve_left hd
      exact child_visible hN ew hw (h' ▸ hb)
    obtain ⟨u,v,eu,ev,sep⟩ := retic_parents hp
    obtain ⟨A,ha⟩ := bare_switch hN
    rcases common_end hN ha (visible_switch hN ha (every u eu))
        (visible_switch hN ha (every v ev)) with hu|hv
    · exact (incomparable_parents hN ev eu sep.symm (reach_lift ha.1 hu)).elim
    exact (incomparable_parents hN eu ev sep (reach_lift ha.1 hv)).elim
  obtain ⟨d,e,_,hb⟩ := twin_other hN hl hr hne h₁ h₂ ep hp (fun h => hne (leaf_last hl h))
    (fun _ _ => .refl)
  exact (ReflTransGen.single e).trans (visible_below hN hb)

lemma before_leaf (hN : N.Normal) (hl : a ∈ N.leaves) (ep : rel N.arcs p a)
    (h : ReflTransGen (rel N.arcs) u a) (hn : u ≠ a) : ReflTransGen (rel N.arcs) u p := by
  obtain ⟨d,t,e⟩ := h.cases_tail.resolve_left hn.symm
  exact parent_eq (leaf_in hN hl (head_nonroot hN ep)) e ep ▸ t

/-- An ordinary cherry is determined by the forbidden alternatives. -/
theorem cherry_iff (N : Network) (hN : N.Normal) (a b : ℤ)
    (hl : a ∈ N.leaves) (hr : b ∈ N.leaves) (hne : a ≠ b) :
    N.Cherry a b ↔ (∀ x, ¬ N.HasTriple a x b) ∧ (∀ x, ¬ N.HasTriple b x a) := by
  constructor
  · intro h
    obtain ⟨p,e,f⟩ := h.2.2.2
    exact ⟨cherry_forbid hN h,cherry_forbid hN ⟨hne.symm,hr,hl,p,f,e⟩⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨p,e⟩ := leaf_parent hN hl hr hne
  obtain ⟨q,f⟩ := leaf_parent hN hr hl hne.symm
  have hp := before_leaf hN hr f (twin_reach hN hl hr hne h₁ h₂ e)
    (fun h => no_leaf_edge (h.symm ▸ hr) e)
  have hq := before_leaf hN hl e (twin_reach hN hr hl hne.symm h₂ h₁ f)
    (fun h => no_leaf_edge (h.symm ▸ hl) f)
  exact ⟨hne,hl,hr,p,e,antisymm_reach hN hq hp ▸ f⟩

lemma cherry_transfer {N M : Network} (hN : N.Normal) (hM : M.Normal)
    (hL : N.leaves = M.leaves) (hR : SameTriples N M) {a b : ℤ} (h : N.Cherry a b) :
    M.Cherry a b := by
  obtain ⟨hne,hl,hr,h₀⟩ := h
  obtain ⟨ha,hb⟩ := (cherry_iff N hN a b hl hr hne).mp ⟨hne,hl,hr,h₀⟩
  exact (cherry_iff M hM a b (hL ▸ hl) (hL ▸ hr) hne).mpr
    ⟨fun x t => ha x ((hR _ _ _).mpr t),fun x t => hb x ((hR _ _ _).mpr t)⟩

end NearStackProof
