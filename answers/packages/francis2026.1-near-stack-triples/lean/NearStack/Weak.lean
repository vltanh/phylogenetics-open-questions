module

public import NearStack.Fork

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N : Network} {A B : Finset Arc} {p q r s u v w x y z a b c d g : ℤ}

namespace Fork
variable (k : Fork N a b p r g) (hN : N.Normal)
include k hN

lemma lift_g (ha : N.Switching A) (h : ReflTransGen (rel A) v c) (hc : c ∈ N.visible g)
    (t : ReflTransGen (rel A) v a) : ReflTransGen (rel A) v g := by
  rcases common_end hN ha h (visible_switch hN ha hc) with w|w
  · exact w
  exact (k.not_a hN (reach_lift ha.1 (w.trans t))).elim

lemma no_ac (hc : c ∈ N.visible g) : ¬ N.HasTriple a c b := by
  rintro ⟨_,_,_,_,_,_,A,v,ha,h,t,hn⟩
  apply hn
  rcases k.choose hN ha with e|e
  · have h' : v ≠ a := fun w => k.a_out hN
      ((leaf_last k.left (w ▸ reach_lift ha.1 t)).symm ▸ hc)
    exact ((step_back hN ha (k.leaf_a hN ha) h h').tail e).tail (k.leaf_b hN ha)
  exact ((k.lift_g hN ha t hc h).tail e).tail (k.leaf_b hN ha)

lemma via_p (hc : c ∈ N.visible g) (hd : d ∈ N.leaves) (hne : d ≠ b)
    (ha : N.Switching A) (h : ReflTransGen (rel A) v b) (t : ReflTransGen (rel A) v d)
    (hn : ¬ ReflTransGen (rel A) v c) : ReflTransGen (rel A) v p := by
  rcases k.choose hN ha with e|e
  · exact k.back hN ha e h t hd hne
  exact (hn ((k.back hN ha e h t hd hne).trans (visible_switch hN ha hc))).elim

lemma transfer (hc : c ∈ N.visible g) (hne : d ≠ a) (h : N.HasTriple b d c) :
    N.HasTriple a d b := by
  obtain ⟨hbd,_,_,_,hd,hl,A,v,ha,h,t,hn⟩ := h
  have hv := k.via_p hN hc hd hbd.symm ha h t hn
  obtain ⟨B,hb,e,he⟩ := switch_at hN ha k.gr
  have h1 := k.preserve hN ha he t hd hbd.symm
  have h2 := k.preserve hN ha he (hv.tail (k.leaf_a hN ha)) k.left k.ne
  refine ⟨hne.symm,hbd.symm,k.ne,k.left,hd,k.right,B,v,hb,h2,h1,?_⟩
  intro hz
  have hc' := (k.back hN hb e hz h1 hd hbd.symm).trans (visible_switch hN hb hc)
  exact hn (k.preserve hN hb (fun i j h => (he i j h).symm) hc' hl
    (fun heq => k.b_out hN (heq ▸ hc)))

lemma display_bc (hc : c ∈ N.visible g) (hx : x ∈ N.leaves) (hn : x ∉ N.visible g)
    (hb : x ≠ b) : N.HasTriple b c x := by
  obtain ⟨A,ha,hu⟩ := avoid_switch hN
    (show Avoid N g x from by
      by_contra he
      exact hn ((mem_visible hN).mpr ⟨hx,tail_node k.gr,he⟩))
  obtain ⟨B,hB,e,he⟩ := switch_at hN ha k.gr
  refine ⟨fun h => k.b_out hN (h.symm ▸ hc),fun h => hn (h ▸ hc),hb.symm,k.right,
    vis_leaf hN hc,hx,B,g,hB,(ReflTransGen.single e).tail (k.leaf_b hN hB),
    visible_switch hN hB hc,?_⟩
  intro t
  exact hu (k.preserve hN hB (fun i j h => (he i j h).symm) t hx hb)

lemma true_weak : WeakCandidate N a b (N.visible g) := by
  refine ⟨visible_nonempty hN (tail_node k.gr),?_,?_,?_⟩
  · intro x hx
    refine mem_sdiff.mpr ⟨vis_leaf hN hx,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · exact k.a_out hN hx
    exact k.b_out hN hx
  · intro c hc x hx
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
    exact ⟨k.display_bc hN hc h₁ (fun h => h₂ (mem_insert_of_mem h))
      (fun h => h₂ (mem_insert.mpr (Or.inl h))), k.no_ac hN hc⟩
  · intro c hc d hd _
    rintro ⟨hn,_,_,_,hl,_,A,v,ha,h,t,hz⟩
    have hv := k.via_p hN hd hl hn.symm ha h t hz
    exact hz ((k.lift_g hN ha t hc (hv.tail (k.leaf_a hN ha))).trans (visible_switch hN ha hd))

end Fork

lemma weak_out {W : Finset ℤ} (hw : WeakCandidate N a b W) (h : c ∈ W) :
    c ∈ N.leaves ∧ c ≠ a ∧ c ≠ b := by
  simpa only [mem_sdiff,mem_insert,mem_singleton,not_or] using hw.2.1 h

lemma weak_subset {W V : Finset ℤ} (hw : WeakCandidate N a b W) (hv : WeakCandidate N a b V)
    (hc : c ∈ W) (hd : c ∈ V) : W ⊆ V := by
  intro x hx
  by_contra hn
  obtain ⟨hxl,_,hxb⟩ := weak_out hw hx
  exact hw.2.2.2 c hc x hx (fun he => hn (he ▸ hd)) (hv.2.2.1 c hd x
    (mem_sdiff.mpr ⟨hxl,fun i => (mem_insert.mp i).elim hxb hn⟩)).1

/-- Weak candidates for fixed ordered leaves coincide or are disjoint. -/
theorem weak_disjoint (N : Network) (a b : ℤ) (W V : Finset ℤ)
    (hw : WeakCandidate N a b W) (hv : WeakCandidate N a b V) : W = V ∨ Disjoint W V := by
  by_cases h : Disjoint W V
  · exact Or.inr h
  obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp h
  exact Or.inl (Subset.antisymm (weak_subset hw hv hc hc') (weak_subset hv hw hc' hc))

/-- Proposition 1. Two triple conditions recover the visibility set once the pair is known. -/
theorem weak_candidate_unique (N : Network) (hN : N.Normal) (a b g : ℤ)
    (h : N.OtherParent a b g) (W : Finset ℤ) :
    WeakCandidate N a b W ↔ W = N.visible g := by
  obtain ⟨p,r,k⟩ := make_fork h
  have hv := k.true_weak hN
  refine ⟨fun hw => ?_, fun he => he.symm ▸ hv⟩
  rcases weak_disjoint N a b W _ hw hv with he|hd
  · exact he
  obtain ⟨c,hc⟩ := hv.1
  obtain ⟨d,hd'⟩ := hw.1
  have h' : c ∈ N.leaves \ insert b W := mem_sdiff.mpr ⟨vis_leaf hN hc,
    fun he => (mem_insert.mp he).elim (weak_out hv hc).2.2
      (fun h => disjoint_left.mp hd h hc)⟩
  obtain ⟨t,hn⟩ := hw.2.2.1 d hd' c h'
  exact (hn (k.transfer hN hc (weak_out hw hd').2.1 t)).elim

end NearStackProof
