module

public import ReticulateTargets.Defs

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M P : Network} {u v w x y : ℕ}

@[ext] lemma ext (hr : N.root = M.root) (ha : N.arcs = M.arcs) : N = M := by
  cases N; cases M; congr

@[simp] lemma mem_children : v ∈ N.children u ↔ N.E u v := by
  simp [children, arcRel, E]

@[simp] lemma mem_parents : u ∈ N.parents v ↔ N.E u v := by
  simp [parents, arcRel, E]

@[simp] lemma root_mem (N : Network) : N.root ∈ N.nodes := by simp [nodes]

lemma mem_nodes : v ∈ N.nodes ↔
    v = N.root ∨ (∃ w, N.E v w) ∨ (∃ u, N.E u v) := by
  simp [nodes, E, arcRel]

lemma E.left (e : N.E x y) : x ∈ N.nodes := mem_nodes.mpr (.inr (.inl ⟨_,e⟩))
lemma E.right (e : N.E x y) : y ∈ N.nodes := mem_nodes.mpr (.inr (.inr ⟨_,e⟩))

lemma E.path (e : N.E x y) : N.Before x y := .single e

lemma Clean.ne (h : N.Clean) (e : N.E x y) : x ≠ y := by
  rintro rfl
  exact h.acyc _ e.path

lemma Clean.rev (h : N.Clean) (e : N.E x y) : ¬ N.E y x :=
  fun f => h.acyc _ (e.path.tail f)

lemma parents_unique : N.parents v = {x} ↔ ∀ u, N.E u v ↔ u = x := by
  simp [Finset.ext_iff]

lemma children_unique : N.children v = {x} ↔ ∀ u, N.E v u ↔ u = x := by
  simp [Finset.ext_iff]

lemma parents_empty : N.parents v = ∅ ↔ ∀ u, ¬N.E u v := by
  simp [Finset.ext_iff]

lemma children_empty : N.children v = ∅ ↔ ∀ u, ¬N.E v u := by
  simp [Finset.ext_iff]

@[simp] lemma indeg_zero : N.inDegree v = 0 ↔ ∀ u, ¬N.E u v := by
  rw [inDegree, card_eq_zero, parents_empty]

@[simp] lemma outdeg_zero : N.outDegree v = 0 ↔ ∀ u, ¬N.E v u := by
  rw [outDegree, card_eq_zero, children_empty]

lemma in_one : N.inDegree v = 1 ↔ ∃ u, N.parents v = {u} := card_eq_one

lemma out_one : N.outDegree v = 1 ↔ ∃ u, N.children v = {u} := card_eq_one

lemma in_two : N.inDegree v = 2 ↔ ∃ u w, u ≠ w ∧ N.parents v = {u,w} := card_eq_two

lemma out_two : N.outDegree v = 2 ↔ ∃ u w, u ≠ w ∧ N.children v = {u,w} := card_eq_two

lemma mem_leaf : v ∈ N.leaves ↔ v ∈ N.nodes ∧ N.outDegree v = 0 := mem_filter

lemma mem_ret : v ∈ N.reticulations ↔ v ∈ N.nodes ∧ N.inDegree v = 2 := mem_filter

lemma parent_of_one (h : N.inDegree v = 1) (e : N.E u v) : N.parents v = {u} := by
  obtain ⟨p,hp⟩ := in_one.mp h
  rwa [(parents_unique.mp hp u).mp e]

lemma child_of_one (h : N.outDegree v = 1) (e : N.E v u) : N.children v = {u} := by
  obtain ⟨p,hp⟩ := out_one.mp h
  rwa [(children_unique.mp hp u).mp e]

lemma in_pos (e : N.E u v) : 0 < N.inDegree v := card_pos.mpr ⟨u,mem_parents.mpr e⟩
lemma out_pos (e : N.E u v) : 0 < N.outDegree u := card_pos.mpr ⟨v,mem_children.mpr e⟩

lemma Binary.clean (h : N.Binary) : N.Clean := ⟨indeg_zero.mp h.1,h.2.2.1⟩

lemma Binary.degree (h : N.Binary) (hv : v ∈ N.nodes) (hne : v ≠ N.root) :
    N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2) ∨
      N.inDegree v = 2 ∧ N.outDegree v = 1 := h.2.2.2 v hv hne

lemma Binary.root_degree (h : N.Binary) :
    N.outDegree N.root = 0 ∨ N.outDegree N.root = 2 := by
  rcases h.2.1 with e|e
  · exact .inr e
  left
  apply outdeg_zero.mpr
  intro x hx
  have := hx.right
  rw [e, mem_singleton] at this
  exact h.clean.ne hx this.symm

lemma Binary.degrees (h : N.Binary) (hv : v ∈ N.nodes) :
    (N.inDegree v = 0 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      (N.inDegree v = 1 ∧ (N.outDegree v = 0 ∨ N.outDegree v = 2)) ∨
      N.inDegree v = 2 ∧ N.outDegree v = 1 := by
  by_cases e : v = N.root
  · subst v; exact .inl ⟨h.1,h.root_degree⟩
  exact .inr (h.degree hv e)

lemma Binary.reachable (h : N.Binary) (hv : v ∈ N.nodes) : N.Reaches N.root v := by
  classical
  let bad := N.nodes.filter fun u => ¬N.Reaches N.root u
  by_contra hn
  have hb : v ∈ bad := mem_filter.mpr ⟨hv,hn⟩
  have more (x) (hx : x ∈ bad) : ∃ y ∈ bad, N.E y x := by
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    have he : x ≠ N.root := by rintro rfl; exact hb .refl
    have hp := h.degree hx he
    have hn : 0 < N.inDegree x := by omega
    obtain ⟨y,hy⟩ := card_pos.mp hn
    have hxy := mem_parents.mp hy
    exact ⟨y,mem_filter.mpr ⟨hxy.left,fun p => hb (p.tail hxy)⟩,hxy⟩
  let up (x : ℕ) := bad.filter fun y => N.Before y x
  obtain ⟨x,hx,min⟩ := exists_min_image bad (fun x => (up x).card) ⟨v,hb⟩
  obtain ⟨y,hy,he⟩ := more x hx
  have hh : up y ⊂ up x := by
    refine ⟨fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.tail he⟩, ?_⟩
    intro back
    exact h.clean.acyc y (mem_filter.mp (back (mem_filter.mpr ⟨hy,he.path⟩))).2
  exact (card_lt_card hh).not_ge (min y hy)

lemma Binary.parent (h : N.Binary) (hv : v ∈ N.nodes) (hne : v ≠ N.root) :
    ∃ u, N.E u v := by
  have hp := h.degree hv hne
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < N.inDegree v by omega)
  exact ⟨u,mem_parents.mp hu⟩

lemma Binary.no_unary (h : N.Binary) (v : ℕ) :
    ¬(N.inDegree v = 1 ∧ N.outDegree v = 1) := by
  rintro ⟨hi,ho⟩
  obtain ⟨x,hx⟩ := out_one.mp ho
  have hv := ((children_unique.mp hx x).mpr rfl).left
  have := h.degrees hv
  omega

lemma Binary.one_leaf_parent (h : N.Binary) (v₁ : v ∈ N.leaves) (ne : v ≠ N.root) :
    N.inDegree v = 1 := by
  obtain ⟨hv,ho⟩ := mem_leaf.mp v₁
  have := h.degree hv ne
  omega

lemma edge_ext (hr : N.root = M.root) (he : ∀ u v, N.E u v ↔ M.E u v) : N = M :=
  ext hr (Finset.ext fun ⟨u,v⟩ => he u v)

end
end Network
end ReticulateTargets
