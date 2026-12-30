module

public import LevelOneCover.Expand

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Binary.phylo (h : N.Binary) : N.Phylo := by
  refine ⟨h.rooted,h.stable,?_⟩
  intro v a d
  have := h.degrees a
  omega

lemma Phylo.full (h : N.Phylo) : N.Display N :=
  ⟨h.normal,N,⟨⟨rfl,Subset.rfl⟩,h.toRooted,Subset.rfl⟩,.refl⟩

lemma Phylo.display (h : N.Phylo) (d : N.Display M) : M.Phylo := by
  have le := d.leaves
  have v := d.nodes
  obtain ⟨s,P,q,m⟩ := d
  refine ⟨m.rooted q.reach,s,?_⟩
  intro x hx a
  have n := h.hybrid x (v hx) (a.trans ((m.in_le x).trans (q.below.in_le x)))
  have t := (m.out_le x).trans (q.below.out_le x)
  have nz : M.outDegree x ≠ 0 := fun e => (show 1 ≠ 0 by decide)
    (n.symm.trans (mem_leaf.mp (le (mem_leaf.mpr ⟨hx,e⟩))).2)
  omega

lemma Phylo.leaf_column (h : N.Phylo) (f : N.E u x) (a : x ∈ N.leaves) :
    N.parents x = {u} := by
  apply parent_of_one _ f
  have := (mem_leaf.mp a).2
  have := h.hybrid x f.right
  have := in_pos f
  omega

lemma Phylo.leaf_drop (h : N.Phylo) (he : N.E x y) (hy : y ∈ N.leaves) :
    y ∉ (N.trim (x,y)).nodes := by
  have ne := he.nonroot h.toClean
  have hu := h.leaf_column he hy
  intro hv
  rcases mem_nodes.mp hv with er|⟨w,hw⟩|⟨w,hw⟩
  · contradiction
  · exact (outdeg_zero.mp (mem_leaf.mp hy).2 _ (trim_edge.mp hw).2).elim
  exact (trim_edge.mp hw).1 ⟨(parents_unique.mp hu w).mp (trim_edge.mp hw).2,rfl⟩

lemma Phylo.trim_rooted (h : N.Phylo) (he : N.E x y)
    (hy : y ∈ N.leaves ∨ 2 ≤ N.inDegree y) : (N.trim (x,y)).Rooted := by
  apply ((N.trim_below _).clean h.toClean).rooted
  intro v hv ne
  obtain ⟨u,hu⟩ := h.parent ((N.trim_below _).nodes hv) ne
  by_cases ev : v = y
  · subst v
    rcases hy with hl|hd
    · rcases mem_nodes.mp hv with er|⟨w,hw⟩|⟨w,hw⟩
      · contradiction
      · exact (outdeg_zero.mp (mem_leaf.mp hl).2 _ (trim_edge.mp hw).2).elim
      exact ⟨w,hw⟩
    have hp : 0 < ((N.parents y).erase x).card := by
      rw [card_erase_of_mem (mem_parents.mpr he)]
      change 0 < N.inDegree y - 1
      omega
    obtain ⟨w,hw⟩ := card_pos.mp hp
    exact ⟨w,mem_parents.mp (by rw [trim_col]; exact hw)⟩
  exact ⟨u,trim_edge.mpr ⟨fun e => ev e.2,hu⟩⟩

lemma robust_leaf_sub (h : 2 ≤ N.outDegree x) : (N.trim (x,y)).leaves ⊆ N.leaves := by
  intro v hv
  obtain ⟨hn,ho⟩ := mem_leaf.mp hv
  refine mem_leaf.mpr ⟨(N.trim_below _).nodes hn,?_⟩
  by_cases e : x = v
  · subst v
    rw [outDegree,trim_row] at ho
    rw [card_erase_eq_ite] at ho
    split at ho
    all_goals unfold outDegree at h; omega
  rw [outDegree,trim_others e] at ho
  exact ho

lemma Phylo.viable (h : N.Phylo) (b : M.Below N) : N.viable M ↔ N.Part M := by
  rw [Network.viable,decide_eq_true_eq]
  constructor
  · rintro ⟨all,sub⟩
    refine ⟨b,(b.clean h.toClean).rooted ?_,sub⟩
    intro v hv ne
    obtain ⟨u,hu⟩ := all v hv ne
    exact ⟨u,mem_parents.mp hu⟩
  intro a
  refine ⟨?_,a.leaves⟩
  intro v hv ne
  obtain ⟨u,f⟩ := a.reach.parent hv ne
  exact ⟨u,mem_parents.mpr f⟩

lemma Phylo.residuals (h : N.Phylo) : M ∈ N.residuals ↔ N.Display M := by
  simp only [Network.residuals,mem_image,mem_filter,mem_powerset]
  constructor
  · rintro ⟨A,⟨sub,v⟩,rfl⟩
    have b : Below ⟨N.root,A⟩ N := ⟨rfl,sub⟩
    have p := (h.viable b).mp v
    obtain ⟨m,s⟩ := contract_normal p.reach (card_le_card b.nodes)
    exact ⟨s,_,p,m⟩
  rintro ⟨s,P,q,m⟩
  obtain ⟨c,t⟩ := contract_normal q.reach (card_le_card q.below.nodes)
  refine ⟨P.arcs,⟨q.below.2,?_⟩,?_⟩
  · rw [← q.below.1];exact (h.viable q.below).mpr q
  rw [← q.below.1]
  exact c.unique m t s

lemma Phylo.trees (h : N.Phylo) : M ∈ N.localTrees ↔ N.TreeDisplay M := by
  simp only [localTrees,mem_image,mem_filter,mem_powerset,Bool.and_eq_true,thin_iff]
  constructor
  · rintro ⟨A,⟨sub,v,k⟩,rfl⟩
    have b : Below ⟨N.root,A⟩ N := ⟨rfl,sub⟩
    have p := (h.viable b).mp v
    obtain ⟨m,s⟩ := contract_normal p.reach (card_le_card b.nodes)
    exact ⟨s,_,p,k,m⟩
  rintro ⟨s,P,q,o,m⟩
  obtain ⟨c,t⟩ := contract_normal q.reach (card_le_card q.below.nodes)
  refine ⟨P.arcs,⟨q.below.2,?_⟩,?_⟩
  · rw [← q.below.1];exact ⟨(h.viable q.below).mpr q,o⟩
  rw [← q.below.1]
  exact c.unique m t s

end
end Network
end LevelOneCover
