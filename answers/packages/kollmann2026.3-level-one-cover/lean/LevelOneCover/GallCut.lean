module

public import LevelOneCover.Detour

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma pair_parents (h : N.Binary) (e : N.E u r) (f : N.E v r) (ne : u ≠ v) :
    N.parents r = {u,v} := by
  apply Eq.symm
  refine eq_of_subset_of_card_le (insert_subset (mem_parents.mpr e)
    (singleton_subset_iff.mpr (mem_parents.mpr f))) ?_
  have two : N.inDegree r ≤ 2 := by have := h.degrees e.right;omega
  simpa [ne,inDegree] using two

lemma pair_choice (h : N.Binary) (e : N.E u r) (f : N.E v r) (ne : u ≠ v)
    (g : N.E w r) : w = u ∨ w = v := by
  have gt := mem_parents.mpr g
  rwa [pair_parents h e f ne,mem_insert,mem_singleton] at gt

lemma descendant_pair (h : N.Binary) (f : N.E u x) (g : N.E u y)
    (n : x ≠ y) (m : z ∈ N.leaves) (p : N.Reaches u z) :
    N.Reaches x z ∨ N.Reaches y z := by
  rcases p.cases_head with e|⟨v,k,t⟩
  · exact (f.not_leaf (e.symm ▸ m)).elim
  have c := mem_children.mpr k
  rw [pair_children h f g n,mem_insert,mem_singleton] at c
  rcases c with rfl|rfl
  · exact .inl t
  exact .inr t

lemma label_ne (h : N.Binary) (f : N.E u x) (g : N.E v y) (n : u ≠ v)
    (m : x ∈ N.leaves) : x ≠ y := by
  rintro rfl
  exact n ((parents_unique.mp (g.leaf_column h m) u).mp f)

namespace Gall
variable (g : N.Gall r)
include g

lemma switch_cut (e : N.E u r) : N.Switching (N.trim (u,r)).arcs := by
  refine ⟨(N.trim_below _).2,?_,?_⟩
  · intro a h n
    exact mem_erase.mpr ⟨fun t => n (by rw [t];exact (mem_ret.mp g.hybrid).2),h⟩
  intro v m
  have eq := g.unique m
  subst v
  obtain ⟨w,ne,f⟩ := other_parent (mem_ret.mp g.hybrid).2 e
  apply card_eq_one.mpr
  refine ⟨(w,r),?_⟩
  ext ⟨v,t⟩
  rw [mem_filter,mem_singleton]
  change (N.trim (u,r)).E v t ∧ t = r ↔ (v,t) = (w,r)
  rw [trim_edge]
  constructor
  · rintro ⟨⟨n,h⟩,rfl⟩
    exact Prod.ext ((pair_choice g.binary e f ne h).resolve_left fun z => n ⟨z,rfl⟩) rfl
  rintro q
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
  exact ⟨⟨fun t => ne t.1.symm,f⟩,rfl⟩

lemma cut_of_switch (s : N.Switching A) : ∃ u, N.E u r ∧ A = (N.trim (u,r)).arcs := by
  obtain ⟨⟨v,z⟩,h⟩ := card_pos.mp (show 0 < (A.filter fun e => e.2 = r).card by
    rw [s.2.2 r g.hybrid];decide)
  obtain ⟨f,e⟩ := mem_filter.mp h
  change z = r at e
  subst z
  have hv : N.E v r := s.1 f
  obtain ⟨u,ne,d⟩ := other_parent (mem_ret.mp g.hybrid).2 hv
  refine ⟨u,d,Subset.antisymm ?_ ?_⟩
  · rintro ⟨a,b⟩ m
    refine mem_erase.mpr ⟨?_,s.1 m⟩
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ne (s.one g.binary f m)
  rintro ⟨a,b⟩ m
  obtain ⟨n,hb⟩ := trim_edge.mp m
  by_cases d' : b = r
  · subst b
    rwa [(pair_choice g.binary hv d ne hb).resolve_right fun c => n ⟨c,rfl⟩]
  exact s.2.1 _ hb (fun z => d' (g.unique (mem_ret.mpr ⟨hb.right,z⟩)))

lemma trim_nodes (e : N.E u r) : (N.trim (u,r)).nodes = N.nodes := by
  refine Subset.antisymm ((N.trim_below _).nodes) ?_
  intro v hv
  by_cases a : v = N.root
  · subst v;exact root_mem _
  by_cases m : v = r
  · subst v
    obtain ⟨x,_,f⟩ := g.child
    exact (show (N.trim (u,r)).E r x from
      trim_edge.mpr ⟨fun q => g.binary.clean.ne e q.1.symm,f⟩).left
  obtain ⟨x,f⟩ := g.binary.parent hv a
  exact (show (N.trim (u,r)).E x v from trim_edge.mpr ⟨fun t => m t.2,f⟩).right

lemma ordinary (e : N.E v r) (n : v ≠ N.root) (f : N.E r x) :
    ∃ y, N.E v y ∧ y ∈ N.leaves ∧ N.PickAt (x,y) (v,r) := by
  obtain ⟨y,_,a,_,l,_⟩ := g.side e.left e.not_leaf n (g.binary.clean.ne e)
  exact ⟨y,a,l,label_ne g.binary f a (g.binary.clean.ne e).symm (g.below f),g.below f,l,
    r,v,f.leaf_column g.binary (g.below f),a.leaf_column g.binary l,
    Or.inr ⟨(g.binary.clean.ne e).symm,(mem_ret.mp g.hybrid).2,e,rfl⟩⟩

lemma ret_leaves (k : N.PickAt p e) : (N.pick p).leaves = N.leaves := by
  refine Subset.antisymm (g.binary.pick_subset p) ?_
  intro x l
  rw [(k.moves g.binary).1.leaves]
  exact trim_leaf_keep l (fun z => g.hybrid_open ((g.first k).1 ▸ (z.symm ▸ l)))

lemma after_deck (k : N.PickAt p (u,r)) (d : Y ⊆ N.leaves) :
    (N.pick p).deck Y = N.hierarchy (N.trim (u,r)).arcs Y := by
  have m := k.moves g.binary
  have e := m.1.leaves.symm.trans (g.ret_leaves k)
  rw [m.1.deck_eq (by rw [e];exact d)]
  simp only [deck,hierarchy,g.trim_nodes k.edge]

lemma descend (f : N.E r x) (p : N.Reaches r y) (m : y ∈ N.leaves) : y = x := by
  rcases p.cases_head with e|⟨v,k,c⟩
  · exact (g.hybrid_open (e.symm ▸ m)).elim
  have eq := (children_unique.mp (child_of_one (ret_degree g.binary g.hybrid) f) _).mp k
  subst v
  exact (leaf_stop (g.below f) c).symm

lemma along (f : N.E u v) (nr : u ≠ N.root) (ne : u ≠ r) :
    ∃ x ∈ N.leaves, N.E u x := by
  obtain ⟨x,_,k,_,l,_⟩ := g.side f.left f.not_leaf nr ne
  exact ⟨_,l,k⟩

end Gall

end
end Network
end LevelOneCover
