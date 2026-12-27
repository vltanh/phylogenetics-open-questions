module

public import CharacterAnchors.Defs

set_option autoImplicit false

@[expose] public section

namespace CharacterAnchors

open Finset Relation

variable {n : ℕ} {N : Network n} {u v w x y z a b : Fin n}

@[simp] lemma parent_iff : u ∈ Parents N v ↔ Arc N u v := by simp [Parents, Arc]

@[simp] lemma child_iff : v ∈ Children N u ↔ Arc N u v := by simp [Children, Arc]

lemma no_child (h : Leaf N u) : ¬ Arc N u v := by
  intro e
  have := child_iff.mpr e
  rw [show Children N u = ∅ from h] at this
  exact notMem_empty _ this

lemma terminal (h : Leaf N u) (p : Anc N u v) : u = v := by
  rcases p.cases_head with h | ⟨_,e,_⟩
  · exact h
  exact (no_child h e).elim

lemma normal_unique (h : Normal N v) (ux : Arc N u v) (wx : Arc N w v) : u = w :=
  card_le_one_iff.mp h (parent_iff.mpr ux) (parent_iff.mpr wx)

lemma parent_pair (h : Hybrid N v) (_uv : Arc N u v) : ∃ w, Arc N w v ∧ w ≠ u := by
  obtain ⟨w,hw,e⟩ := exists_mem_ne h u
  exact ⟨w,parent_iff.mp hw,e⟩

lemma two_children (g : GraphAxioms N) (hu : u ∉ N.observed) :
    1 < (Children N u).card :=
  lt_of_not_ge fun e => hu (g.2.2.2.1 _ e)

lemma backward (g : GraphAxioms N) (h : Arc N u v) (p : Anc N v u) : False :=
  (g.1 _).2 (TransGen.trans_left (.single h) p)

lemma edge_ne (g : GraphAxioms N) (h : Arc N u v) : u ≠ v := by
  rintro rfl
  exact backward g h .refl

lemma antisymmetric (g : GraphAxioms N) (p : Anc N u v) (q : Anc N v u) : u = v := by
  rcases p.cases_head with e | ⟨_,a,b⟩
  · exact e
  exact (backward g a (b.trans q)).elim

lemma distinct_parents (g : GraphAxioms N) (xv : Arc N x v) (yv : Arc N y v)
    (ne : x ≠ y) : ¬ Anc N x y :=
  fun p => g.2.1 _ _ xv ⟨y, ne.symm, edge_ne g yv, p, .single yv⟩

lemma distinct_children (g : GraphAxioms N) (vx : Arc N v x) (vy : Arc N v y)
    (ne : x ≠ y) : ¬ Anc N x y :=
  fun p => g.2.1 _ _ vy ⟨x, (edge_ne g vx).symm, ne, .single vx, p⟩

lemma normal_path_anc (p : NormalPath N u v) : Anc N u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ReflTransGen.tail ih e.1

lemma normal_last (p : NormalPath N u v) (ne : u ≠ v) : Normal N v := by
  rcases p.cases_tail with e | ⟨_,_,h⟩
  · exact (ne e.symm).elim
  exact h.2

lemma end_hybrid (p : NormalPath N u v) (hh : Hybrid N v) : u = v := by
  by_contra ne
  exact Nat.not_succ_le_self 1 (le_trans hh (normal_last p ne))

lemma normal_cut (p : NormalPath N u v) (h : Anc N z v) :
    Anc N z u ∨ NormalPath N u z ∧ NormalPath N z v := by
  induction p with
  | refl => exact .inl h
  | @tail b c p e ih =>
    rcases h.cases_tail with eq | ⟨w,hw,ew⟩
    · subst c
      exact .inr ⟨.tail p e,.refl⟩
    have eq := normal_unique e.2 ew e.1
    subst w
    rcases ih hw with q | ⟨r,s⟩
    · exact .inl q
    exact .inr ⟨r, .tail s e⟩

lemma separate_branch (g : GraphAxioms N) (vx : Arc N v x) (vy : Arc N v y)
    (ne : x ≠ y) (p : NormalPath N y b) : ¬ Anc N x b := by
  intro h
  rcases normal_cut p h with q | ⟨r,_⟩
  · exact distinct_children g vx vy ne q
  exact distinct_children g vy vx ne.symm (normal_path_anc r)

lemma different_ends (g : GraphAxioms N) (vx : Arc N v x) (vy : Arc N v y)
    (ne : x ≠ y) (p : NormalPath N x a) (q : NormalPath N y b) : a ≠ b := by
  rintro rfl
  exact separate_branch g vx vy ne q (normal_path_anc p)

lemma branch_meet (g : GraphAxioms N) (vx : Arc N v x) (vy : Arc N v y)
    (nx : Normal N x) (ne : x ≠ y) (p : NormalPath N x a) (q : NormalPath N y b)
    (za : Anc N z a) (zb : Anc N z b) : Anc N z v := by
  rcases normal_cut p za with zx | ⟨xz,_⟩
  · rcases zx.cases_tail with eq | ⟨w,zw,wx⟩
    · subst z
      exact (separate_branch g vx vy ne q zb).elim
    rw [normal_unique nx wx vx] at zw
    exact zw
  exact (separate_branch g vx vy ne q ((normal_path_anc xz).trans zb)).elim

lemma hidden_fork (g : GraphAxioms N) (hu : u ∉ N.observed) :
    ∃ x y a b, Arc N u x ∧ Arc N u y ∧ Normal N x ∧ x ≠ y ∧
      a ∈ N.observed ∧ b ∈ N.observed ∧ NormalPath N x a ∧ NormalPath N y b := by
  obtain ⟨a,ha,p⟩ := g.2.2.2.2 u
  rcases p.cases_head with eq | ⟨x,⟨ux,nx⟩,q⟩
  · exact (hu (eq ▸ ha)).elim
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (two_children g hu) x
  obtain ⟨b,hb,r⟩ := g.2.2.2.2 y
  exact ⟨x,y,a,b,ux,child_iff.mp hy,nx,ne.symm,ha,hb,q,r⟩

noncomputable def depthSet (N : Network n) (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => Anc N w v

lemma depth_grows (g : GraphAxioms N) (p : Arc N u v) :
    (depthSet N u).card < (depthSet N v).card := by
  classical
  have mem (a b : Fin n) : a ∈ depthSet N b ↔ Anc N a b := by simp [depthSet]
  apply card_lt_card
  refine ⟨fun x hx => (mem _ _).mpr ((mem _ _ |>.mp hx).tail p), ?_⟩
  intro bad
  exact backward g p ((mem _ _).mp (bad ((mem _ _).mpr .refl)))

end CharacterAnchors
