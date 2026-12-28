module

public import ReticulateTargets.Pick

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y z : ℕ} {p : Pair} {e : Arc}

abbrev Perm := Equiv.Perm ℕ

variable (σ : Perm)

def act (σ : Perm) (e : Arc) : Arc := (σ e.1,σ e.2)

def ren (N : Network) (σ : Perm) : Network :=
  ⟨σ N.root,N.arcs.image (act σ)⟩

@[simp] lemma ren_root (N : Network) : (N.ren σ).root = σ N.root := rfl

@[simp] lemma ren_edge :
    (N.ren σ).E (σ x) (σ y) ↔ N.E x y := by
  simp [ren,act,E,arcRel]

@[simp] lemma ren_node : σ x ∈ (N.ren σ).nodes ↔ x ∈ N.nodes := by
  rw [mem_nodes, mem_nodes]
  simp only [ren_root,σ.injective.eq_iff]
  rw [σ.surjective.exists (p := fun w => (N.ren σ).E (σ x) w), σ.surjective.exists (p := fun u => (N.ren σ).E u (σ x))]
  simp

@[simp] lemma ren_nodes (N : Network) : (N.ren σ).nodes = N.nodes.image σ := by
  ext v
  obtain ⟨x,rfl⟩ := σ.surjective v
  simp

@[simp] lemma ren_parents (N : Network) (x : ℕ) :
    (N.ren σ).parents (σ x) = (N.parents x).image σ := by
  ext v
  obtain ⟨y,rfl⟩ := σ.surjective v
  simp

@[simp] lemma ren_children (N : Network) (x : ℕ) :
    (N.ren σ).children (σ x) = (N.children x).image σ := by
  ext v
  obtain ⟨y,rfl⟩ := σ.surjective v
  simp

@[simp] lemma ren_in (N : Network) (x : ℕ) : (N.ren σ).inDegree (σ x) = N.inDegree x := by
  simp [inDegree,card_image_of_injective _ σ.injective]

@[simp] lemma ren_out (N : Network) (x : ℕ) : (N.ren σ).outDegree (σ x) = N.outDegree x := by
  simp [outDegree,card_image_of_injective _ σ.injective]

@[simp] lemma ren_leaf : σ x ∈ (N.ren σ).leaves ↔ x ∈ N.leaves := by
  rw [mem_leaf,mem_leaf,ren_node,ren_out]

@[simp] lemma ren_ret : σ x ∈ (N.ren σ).reticulations ↔ x ∈ N.reticulations := by
  rw [mem_ret,mem_ret,ren_node,ren_in]

lemma ren_leaves (N : Network) : (N.ren σ).leaves = N.leaves.image σ := by
  ext v
  obtain ⟨x,rfl⟩ := σ.surjective v
  simp

lemma ren_rets (N : Network) : (N.ren σ).reticulations = N.reticulations.image σ := by
  ext v
  obtain ⟨x,rfl⟩ := σ.surjective v
  simp

@[simp] lemma ren_symm (N : Network) : (N.ren σ).ren σ.symm = N := by
  apply edge_ext (by simp)
  intro x y
  simpa only [σ.symm_apply_apply] using (ren_edge (N := N.ren σ) (x := σ x) (y := σ y) σ.symm).trans
    (ren_edge σ)

@[simp] lemma symm_ren (N : Network) : (N.ren σ.symm).ren σ = N := ren_symm σ.symm N

lemma ren_trim (N : Network) (e : Arc) : (N.trim e).ren σ = (N.ren σ).trim (act σ e) := by
  refine edge_ext rfl ?_
  rcases e with ⟨u,v⟩
  intro a b
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨y,rfl⟩ := σ.surjective b
  simp [act]

lemma ren_ext {M : Network} (h : (N.ren σ).root = M.root)
    (e : ∀ x y, M.E (σ x) (σ y) ↔ N.E x y) : N.ren σ = M := by
  apply edge_ext h
  intro a b
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨y,rfl⟩ := σ.surjective b
  rw [ren_edge, e]

lemma ren_tg {f g : ℕ → ℕ → Prop}
    (h : ∀ x y, f x y → g (σ x) (σ y)) (e : TransGen f x y) :
    TransGen g (σ x) (σ y) := by
  induction e with
  | single e => exact .single (h _ _ e)
  | tail _ e ih => exact ih.tail (h _ _ e)

lemma Clean.ren (h : N.Clean) : (N.ren σ).Clean := by
  constructor
  · intro u he
    obtain ⟨a,rfl⟩ := σ.surjective u
    exact h.root a ((ren_edge σ).mp he)
  intro u ht
  refine h.acyc (σ.symm u) (ren_tg σ.symm ?_ ht)
  intro x y he
  obtain ⟨a,rfl⟩ := σ.surjective x
  obtain ⟨b,rfl⟩ := σ.surjective y
  simpa using he

lemma Binary.ren (h : N.Binary) : (N.ren σ).Binary := by
  refine ⟨by rw [ren_root,ren_in,h.1],?_,(h.clean.ren σ).acyc,?_⟩
  · rcases h.2.1 with e|e
    · exact .inl (by rw [ren_root,ren_out,e])
    exact .inr (by simp [e])
  intro x hx he
  obtain ⟨v,rfl⟩ := σ.surjective x
  rw [ren_in,ren_out]
  exact h.degree ((ren_node σ).mp hx) (by simpa using he)

lemma Rooted.ren (h : N.Rooted) : (N.ren σ).Rooted := by
  apply (h.toClean.ren σ).rooted
  intro x hx he
  obtain ⟨v,rfl⟩ := σ.surjective x
  obtain ⟨u,hu⟩ := h.parent ((ren_node σ).mp hx) (by simpa using he)
  exact ⟨σ u,(ren_edge σ).mpr hu⟩

lemma Can.ren (h : N.Can x y) : (N.ren σ).Can (σ x) (σ y) := by
  refine ⟨by simp [h.out],?_⟩
  rw [ren_root,ren_in,σ.injective.eq_iff]
  exact h.incoming

lemma remap_ren (x y z : ℕ) :
    remap (σ x) (σ y) (σ z) = σ (remap x y z) := by
  by_cases e : z = x <;> simp [remap,e]

lemma Step.ren (h : N.Step M) : (N.ren σ).Step (M.ren σ) := by
  obtain ⟨h,x,y,hc,rfl⟩ := h
  refine ⟨h.ren σ,_,_,hc.ren σ,?_⟩
  refine ren_ext σ (remap_ren σ x y N.root).symm ?_
  intro a b
  rw [splice_edge,splice_edge,σ.injective.ne_iff]
  rw [σ.surjective.exists (p := fun t => (N.ren σ).E (σ a) t ∧ remap (σ x) (σ y) t = σ b)]
  simp [remap_ren]

lemma Moves.ren (h : N.Moves M) : (N.ren σ).Moves (M.ren σ) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.ren σ)

lemma PickAt.ren (h : N.PickAt p e) : (N.ren σ).PickAt (act σ p) (act σ e) := by
  obtain ⟨hn,hx,hy,u,v,hu,hv,b⟩ := h
  refine ⟨σ.injective.ne hn,(ren_leaf σ).mpr hx,(ren_leaf σ).mpr hy,σ u,σ v,
    by simp [act,hu],by simp [act,hv],?_⟩
  rcases b with ⟨he,rfl⟩|⟨ne,hi,he,rfl⟩
  · exact .inl ⟨congrArg σ he,rfl⟩
  exact .inr ⟨σ.injective.ne ne,by rw [ren_in,hi],(ren_edge σ).mpr he,rfl⟩

@[simp] lemma act_symm (p : Pair) : act σ.symm (act σ p) = p := by simp [act]

lemma ren_pick (h : N.Binary) (p : Pair) :
    (N.pick p).ren σ = (N.ren σ).pick (act σ p) := by
  by_cases e : N.pick p = N
  · rw [e]
    rcases (N.ren σ).pick_cases (act σ p) with eq|⟨_,hp⟩
    · exact eq.symm
    have := (hp.ren σ.symm).changes
    rw [ren_symm,act_symm] at this
    contradiction
  obtain ⟨a,ha⟩ := (N.pick_cases p).resolve_left e
  have mv := ((ha.moves h).1.ren σ)
  rw [ren_trim] at mv
  exact mv.unique ((ha.ren σ).moves (h.ren σ)).1 ((h.pick p).ren σ).stable
    (((h.ren σ).pick _).stable)

end
end Network
end ReticulateTargets
