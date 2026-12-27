module

public import CharacterAnchors.Origins

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {i : ℕ} {x a p q u : Fin n}

lemma leaf_origin_support (h : SimpleHomoplasy N) (hx : x ∈ N.observed) (hl : Leaf N x) (hi : i ∈ N.origin x) :
    support N i = {x} := by
  exact eq_singleton_iff_unique_mem.mpr ⟨mem_support.mpr ⟨hx,h.2.1 _ hi⟩,
    fun _ hy => (terminal hl (origin_ancestor h hi (mem_support.mp hy).2)).symm⟩

theorem privateAtLeaf {n : ℕ} {N : Network n} {x : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : x ∈ N.observed) :
    support N i = {x} ↔ Leaf N x ∧ i ∈ N.origin x := by
  refine ⟨?_,fun p => leaf_origin_support hn hx p.1 p.2⟩
  intro hs
  have hi := (mem_support.mp (show x ∈ support N i by simp [hs])).2
  obtain ⟨u,hu,ux⟩ := trace_site hn hi
  have eq : x = u := antisymmetric hn.1
    ((origin_meet hn hu).2 x (by simp [hs]; exact .refl)) ux
  subst u
  refine ⟨?_,hu⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨a,ha,p⟩ := hn.1.2.2.2.2 c
  have h := transmitted hn hu (child_iff.mp hc) ha p
  rw [hs,mem_singleton] at h
  subst a
  exact backward hn.1 (child_iff.mp hc) (normal_path_anc p)

lemma leaf_observed (h : GraphAxioms N) (hl : Leaf N x) : x ∈ N.observed :=
  h.2.2.2.1 x (by rw [show Children N x = ∅ from hl]; simp)

theorem privateSet {n : ℕ} {N : Network n} {x : Fin n}
    (h : SimpleHomoplasy N) (hl : Leaf N x) : privateSites N x = N.origin x := by
  ext i
  simp only [privateSites,mem_filter,privateAtLeaf h (leaf_observed h.1 hl),hl,true_and]
  exact and_iff_right_of_imp fun p => h.2.1 _ p

lemma pair_mem (h : support N i = {x,p}) :
    (x ∈ N.observed ∧ i ∈ N.mutated x) ∧ (p ∈ N.observed ∧ i ∈ N.mutated p) :=
  ⟨mem_support.mp (by simp [h]),mem_support.mp (by simp [h])⟩

lemma swap_pair (h : support N i = {x,p}) : support N i = {p,x} :=
  h.trans (pair_comm _ _)

lemma unique_pair_child (h : SimpleHomoplasy N) (hs : support N i = {x,p})
    (o : i ∈ N.origin p) (pc : Arc N p a) {b : Fin n} (hb : b ∈ N.observed)
    (path : NormalPath N a b) : b = x := by
  have hi := transmitted h o pc hb path
  rw [hs,mem_insert,mem_singleton] at hi
  rcases hi with eq | eq
  · exact eq
  subst b
  exact (backward h.1 pc (normal_path_anc path)).elim

lemma pair_child (h : SimpleHomoplasy N) (ne : x ≠ p) (hs : support N i = {x,p})
    (o : i ∈ N.origin p) :
    ∃ c, Children N p = {c} ∧ Arc N p c ∧ NormalPath N c x := by
  have px := origin_ancestor h o (pair_mem hs).1.2
  rcases px.cases_head with bad | ⟨c,pc,_⟩
  · exact (ne bad.symm).elim
  obtain ⟨a,ha,r⟩ := h.1.2.2.2.2 c
  have eq := unique_pair_child h hs o pc ha r
  subst a
  refine ⟨c,eq_singleton_iff_unique_mem.mpr ⟨child_iff.mpr pc,?_⟩,pc,r⟩
  intro d hd
  obtain ⟨b,hb,s⟩ := h.1.2.2.2.2 d
  by_contra bad
  exact different_ends h.1 (child_iff.mp hd) pc bad s r
    (unique_pair_child h hs o (child_iff.mp hd) hb s)

lemma hidden_pair (h : SimpleHomoplasy N) (hs : support N i = {x,p})
    (o : i ∈ N.origin u) (hu : u ∉ N.observed) :
    ∃ c d, Arc N u c ∧ Arc N u d ∧ c ≠ d ∧
      NormalPath N c x ∧ NormalPath N d p ∧ (Normal N c ∨ Normal N d) := by
  obtain ⟨c,d,a,b,uc,ud,nc,ne,ha,hb,r,s⟩ := hidden_fork h.1 hu
  have ab := different_ends h.1 uc ud ne r s
  have sa := transmitted h o uc ha r
  have sb := transmitted h o ud hb s
  simp only [hs,mem_insert,mem_singleton] at sa sb
  rcases sa with rfl | rfl <;> rcases sb with h'|h'
  · exact (ab h'.symm).elim
  · subst b
    exact ⟨c,d,uc,ud,ne,r,s,.inl nc⟩
  · subst b
    exact ⟨d,c,ud,uc,ne.symm,s,r,.inr nc⟩
  exact (ab h'.symm).elim

theorem pairsAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hne : x ≠ a) (hs : support N i = {x, a}) :
    ∃ u, i ∈ N.origin u ∧ Arc N u x ∧ NormalPath N u a := by
  obtain ⟨u,o,_⟩ := trace_site hn (pair_mem hs).2.2
  by_cases hu : u ∈ N.observed
  · have mem := mem_support.mpr ⟨hu,hn.2.1 _ o⟩
    rw [hs,mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact (hne (terminal hx (origin_ancestor hn o (pair_mem hs).2.2))).elim
    obtain ⟨c,_,e,r⟩ := pair_child hn hne hs o
    exact ⟨u,o,(end_hybrid r hh) ▸ e,.refl⟩
  obtain ⟨c,d,uc,ud,_,r,s,nc|nd⟩ := hidden_pair hn hs o hu
  · have eq := end_hybrid r hh
    subst c
    exact (Nat.not_succ_le_self 1 (le_trans hh nc)).elim
  exact ⟨u,o,(end_hybrid r hh) ▸ uc, .head ⟨ud,nd⟩ s⟩

theorem sampledAnchor {n : ℕ} {N : Network n} {x a : Fin n} {i : ℕ}
    (hn : SimpleHomoplasy N) (hx : Leaf N x) (hh : Hybrid N x)
    (hp : Parents N x ⊆ N.observed) (hne : x ≠ a) (hs : support N i = {x, a}) :
    Arc N a x := by
  obtain ⟨u,hu,ux,_⟩ := pairsAnchor hn hx hh hne hs
  have mem := mem_support.mpr ⟨hp (parent_iff.mpr ux),hn.2.1 _ hu⟩
  rw [hs,mem_insert,mem_singleton] at mem
  exact (mem.resolve_left (edge_ne hn.1 ux)) ▸ ux

end CharacterAnchors
