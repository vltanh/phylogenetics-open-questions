module

public import LevelOneCover.Routing

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {k : ℕ}

lemma routing_iff (h : N.Phylo) : A ∈ N.routings ↔ N.Routing A := by
  rw [routings,mem_filter]
  have eq (v) : (Network.parents ⟨N.root,A⟩ v).card = 1 ↔ ∃! u, (u,v) ∈ A := by
    rw [card_eq_one]
    constructor
    · rintro ⟨u,m⟩
      exact ⟨u,(parents_unique.mp m u).mpr rfl,fun w f => (parents_unique.mp m w).mp f⟩
    rintro ⟨u,f,j⟩
    exact ⟨u,parents_unique.mpr fun w => ⟨j w,fun t => t.symm ▸ f⟩⟩
  simp only [mem_image,mem_powerset,eq]
  constructor
  · rintro ⟨⟨D,s,rfl⟩,q⟩
    exact ⟨union_subset sdiff_subset (s.trans (filter_subset _ _)),q⟩
  rintro ⟨s,q⟩
  refine ⟨⟨A ∩ N.ambiguous,inter_subset_right,?_⟩,q⟩
  ext ⟨u,v⟩
  rw [mem_union,mem_sdiff,mem_inter]
  have must (e : N.E u v) (m : (u,v) ∉ N.ambiguous) : (u,v) ∈ A := by
    have d : N.inDegree v = 1 := by
      have r : ¬ 2 ≤ N.inDegree v := fun n => m (mem_filter.mpr ⟨e,n⟩)
      have := in_pos e
      omega
    obtain ⟨w,f,_⟩ := q v e.right (e.nonroot h.toClean)
    have a := (parents_unique.mp (parent_of_one d e) w).mp (s f)
    exact a ▸ f
  constructor
  · exact fun z => z.elim (fun ⟨e,m⟩ => must e m) And.left
  intro z
  by_cases k : (u,v) ∈ N.ambiguous
  · exact .inr ⟨z,k⟩
  exact .inl ⟨s z,k⟩

lemma back_mem : x ∈ back A Z ↔ x ∈ Z ∨ ∃ y ∈ Z, (x,y) ∈ A := by
  simp [back,and_comm]

lemma ancestry_mem (s : A ⊆ N.arcs) (d : Z ⊆ N.nodes)
    (n : N.nodes.card ≤ k + Z.card) :
    x ∈ ancestry A k Z ↔ ∃ y ∈ Z, ReflTransGen (arcRel A) x y := by
  have finish {U : Finset ℕ} (e : back A U = U) :
      x ∈ U ↔ ∃ y ∈ U, ReflTransGen (arcRel A) x y := by
    refine ⟨fun l => ⟨_,l,.refl⟩,?_⟩
    rintro ⟨y,m,p⟩
    induction p with
    | refl => exact m
    | tail _ f ih => exact ih (e ▸ (back_mem.mpr (.inr ⟨_,m,f⟩)))
  have sub {U : Finset ℕ} (z : U ⊆ N.nodes) : back A U ⊆ N.nodes := by
    intro v m
    rcases back_mem.mp m with a|⟨w,_,e⟩
    · exact z a
    exact (show N.E v w from s e).left
  induction k generalizing Z with
  | zero =>
    rw [ancestry]
    have t := eq_of_subset_of_card_le d (by omega)
    apply finish
    exact Subset.antisymm ((sub d).trans t.symm.subset) (subset_union_left)
  | succ k ih =>
    rw [ancestry]
    split
    · exact finish ‹_›
    rename_i ne
    have lt := card_lt_card (show Z ⊂ back A Z from
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left,Ne.symm ne⟩)
    refine (ih (sub d) (by omega)).trans ?_
    constructor
    · rintro ⟨v,m,p⟩
      rcases back_mem.mp m with a|⟨w,l,f⟩
      · exact ⟨_,a,p⟩
      exact ⟨w,l,p.tail f⟩
    rintro ⟨_,m,p⟩
    exact ⟨_,mem_union_left _ m,p⟩

lemma readout_eq (s : A ⊆ N.arcs) (d : Y ⊆ N.leaves) :
    N.readout A Y = contract N.nodes.card (N.traced A Y) := by
  unfold readout
  dsimp only
  apply congrArg (contract _)
  refine edge_ext rfl ?_
  intro u v
  rw [traced_edge]
  change (u,v) ∈ (A.filter fun e => e.2 ∈ ancestry A N.nodes.card Y) ↔ _
  rw [mem_filter,ancestry_mem s (d.trans N.leaf_nodes) (by omega)]

lemma Phylo.routed (h : N.Phylo) : M ∈ N.byRouting ↔ N.TreeDisplay M := by
  simp only [byRouting,mem_biUnion,mem_image,mem_erase,mem_powerset,routing_iff h]
  constructor
  · rintro ⟨A,a,Y,⟨n,d⟩,rfl⟩
    rw [readout_eq a.1 d]
    obtain ⟨p,_⟩ := traced_core h.toClean a.1 (fun v m i => (a.2 v m i).exists) d
      (ne_empty_iff_nonempty.mp n)
    obtain ⟨g,t⟩ := contract_normal p.reach (card_le_card p.below.nodes)
    refine ⟨t,_,p,?_,g⟩
    intro u v z f j
    have e := p.below.edge f
    exact (a.2 z e.right (e.nonroot h.toClean)).unique (traced_edge.mp f).1 (traced_edge.mp j).1
  rintro ⟨k,P,p,o,m⟩
  obtain ⟨f,u,z⟩ := p.parent_rule o h.toRooted
  have a := routing_of_parent f u
  refine ⟨_,a,_,⟨ne_empty_iff_nonempty.mpr p.reach.toClean.leaves,p.leaves⟩,?_⟩
  rw [readout_eq a.1 p.leaves,z]
  obtain ⟨g,t⟩ := contract_normal p.reach (card_le_card p.below.nodes)
  exact g.unique m t k

lemma Phylo.routedTest (h : N.Phylo) (b : Bool) :
    Network.routedTest b N ↔ FiniteOrchardCover b N := by
  simp only [Network.routedTest,decide_eq_true_eq,h.routed,h.test le_rfl,h.shows_cover,h.cover]

end
end Network
end LevelOneCover
