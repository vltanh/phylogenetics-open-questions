module

public import ReticulateTargets.Bridge

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H : Network} {x y z u v w a b : ℕ} {e : Arc}

def crown (N : Network) (y : ℕ) : Network :=
  ⟨N.root,N.arcs.filter fun e => ¬N.Reaches y e.1⟩

def branch (N : Network) (y : ℕ) : Network :=
  ⟨y,N.arcs.filter fun e => N.Reaches y e.1⟩

lemma crown_edge : (N.crown y).E a b ↔ N.E a b ∧ ¬N.Reaches y a := mem_filter

lemma branch_edge : (N.branch y).E a b ↔ N.E a b ∧ N.Reaches y a := mem_filter

lemma crown_below (N : Network) (y : ℕ) : (N.crown y).Below N :=
  ⟨rfl,filter_subset _ _⟩

lemma crown_out (hn : ¬N.Reaches y a) : (N.crown y).outDegree a = N.outDegree a := by
  have e : (N.crown y).children a = N.children a := by ext;simp [crown_edge,hn]
  rw [outDegree,e];rfl

lemma crown_in (hn : ¬N.Reaches y a) : (N.crown y).inDegree a = N.inDegree a := by
  have e : (N.crown y).parents a = N.parents a := by
    ext v
    rw [mem_parents,mem_parents,crown_edge]
    exact and_iff_left_of_imp fun t q => hn (q.tail t)
  rw [inDegree,e];rfl

lemma branch_out (hn : N.Reaches y a) : (N.branch y).outDegree a = N.outDegree a := by
  have e : (N.branch y).children a = N.children a := by ext;simp [branch_edge,hn]
  rw [outDegree,e];rfl

lemma Gateway.branch_in (g : N.Gateway x y) (hn : N.Reaches y a) (ne : a ≠ y) :
    (N.branch y).inDegree a = N.inDegree a := by
  have e : (N.branch y).parents a = N.parents a := by
    ext v
    rw [mem_parents,mem_parents,branch_edge]
    exact and_iff_left_of_imp fun t => by
      by_contra h
      exact ne (congrArg Prod.snd (g t h hn))
  rw [inDegree,e];rfl

lemma Gateway.shared (g : N.Gateway x y) (h : N.Clean) (e : N.E x y)
    (ha : a ∈ (N.crown y).nodes) (hn : N.Reaches y a) : a = y := by
  rcases mem_nodes.mp ha with eq|⟨_,f⟩|⟨_,f⟩
  · subst a;exact (h.no_root_path e hn).elim
  · exact ((crown_edge.mp f).2 hn).elim
  obtain ⟨f,hh⟩ := crown_edge.mp f
  exact congrArg Prod.snd (g f hh hn)

lemma branch_node (ha : a ∈ (N.branch y).nodes) : N.Reaches y a := by
  rcases mem_nodes.mp ha with eq|⟨_,f⟩|⟨_,f⟩
  · subst a;exact .refl
  · exact (branch_edge.mp f).2
  obtain ⟨f,hh⟩ := branch_edge.mp f
  exact hh.tail f

lemma Gateway.link (g : N.Gateway x y) (h : N.Clean) (e : N.E x y) :
    (N.crown y).Link (N.branch y).root (N.branch y) := by
  have f := crown_edge.mpr ⟨e,h.no_back e⟩
  exact ⟨mem_leaf.mpr ⟨f.right,outdeg_zero.mpr fun _ t => (crown_edge.mp t).2 .refl⟩,
    fun _ ha hb => g.shared h e ha (branch_node hb)⟩

lemma branch_fill (N : Network) (y : ℕ) :
    (N.crown y).fill (N.branch y).root (N.branch y) = N := by
  rw [fill_self_root]
  refine ext rfl ?_
  change (N.arcs.filter fun e => ¬N.Reaches y e.1) ∪
    (N.arcs.filter fun e => N.Reaches y e.1) = N.arcs
  ext a
  simp only [mem_union,mem_filter]
  by_cases he : N.Reaches y a.1 <;> simp [he]

lemma Binary.root_two (h : N.Binary) (ne : N.arcs ≠ ∅) : N.outDegree N.root = 2 := by
  refine h.root_degree.resolve_left fun e => ne ?_
  exact congrArg arcs (tip_of_root h.rooted (mem_leaf.mpr ⟨root_mem _,e⟩))

lemma Gateway.crown_binary (g : N.Gateway x y) (h : N.Binary) (e : N.E x y) :
    (N.crown y).Binary := by
  have c := (N.crown_below y).clean h.clean
  have f := crown_edge.mpr ⟨e,h.clean.no_back e⟩
  have nd := h.clean.no_root_path e
  refine ⟨indeg_zero.mpr c.root,Or.inl ((crown_out nd).trans
    (h.root_two (ne_empty_iff_nonempty.mpr ⟨_,e⟩))),c.acyc,?_⟩
  intro a ha hn
  by_cases eq : a = y
  · subst a
    have hp : (N.crown y).parents y = {x} := by
      refine parents_unique.mpr fun u => ⟨fun t => ?_,fun t => t.symm ▸ f⟩
      exact (parents_unique.mp (gateway_single h.clean g e) u).mp (crown_edge.mp t).1
    exact Or.inl ⟨in_one.mpr ⟨_,hp⟩,Or.inl (mem_leaf.mp (g.link h.clean e).hole).2⟩
  have hd : ¬N.Reaches y a := fun p => eq (g.shared h.clean e ha p)
  rw [crown_in hd,crown_out hd]
  exact h.degree ((N.crown_below y).nodes ha) hn

lemma Gateway.branch_binary (g : N.Gateway x y) (h : N.Binary) (e : N.E x y)
    (n : y ∉ N.leaves) : (N.branch y).Binary := by
  have d : N.inDegree y = 1 := in_one.mpr ⟨_,gateway_single h.clean g e⟩
  have k : N.outDegree y ≠ 0 := fun q => n (mem_leaf.mpr ⟨e.right,q⟩)
  have p : N.outDegree y = 2 := by have := h.degrees e.right;omega
  have incl : (N.branch y).E ≤ N.E := fun _ _ t => (branch_edge.mp t).1
  refine ⟨indeg_zero.mpr ?_,Or.inl ((branch_out (N := N) (y := y) .refl).trans p),
    fun u q => h.clean.acyc u (TransGen.mono incl _ _ q),?_⟩
  · intro u f
    obtain ⟨he,hp⟩ := branch_edge.mp f
    exact h.clean.no_back he hp
  intro a ha hn
  have hr := branch_node ha
  rw [g.branch_in hr hn,branch_out hr]
  obtain eq|⟨u,_,he⟩ := hr.cases_tail
  · exact (hn eq).elim
  exact h.degree he.right (fun eq => h.clean.root _ (eq ▸ he))

end
end Network
end ReticulateTargets
