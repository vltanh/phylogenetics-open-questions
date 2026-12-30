module

public import LevelOneCover.WideTest

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma OneParent.via (d : N.OneParent) (f : N.E u x) (p : N.Reaches v x) (n : v ≠ x) :
    N.Reaches v u := by
  rcases p.cases_tail with eq|⟨w,q,g⟩
  · exact (n eq.symm).elim
  exact d g f ▸ q

lemma Phylo.fork (h : N.Phylo) (d : N.OneParent) (e : N.E u x) :
    ∃ v, N.E u v ∧ x ≠ v := by
  by_contra a
  push Not at a
  apply h.normal u x
  refine ⟨children_unique.mpr fun v => ⟨fun f => (a _ f).symm,fun t => t.symm ▸ e⟩,?_⟩
  by_cases k : u = N.root
  · exact .inl k
  have := d.bound u
  obtain ⟨_,f⟩ := h.parent e.left k
  exact .inr (by have := in_pos f; omega)

lemma Phylo.big (h : N.Phylo) (d : N.OneParent) (e : N.E u x) (l : x ∈ N.leaves) :
    2 ≤ (N.cluster N.leaves u).card := by
  obtain ⟨v,f,n⟩ := h.fork d e
  obtain ⟨z,m,p⟩ := h.toClean.sink f.right
  have ne : x ≠ z := by
    rintro rfl
    exact h.toClean.no_back f (d.via e p n.symm)
  have t : ({x,z} : Finset ℕ) ⊆ N.cluster N.leaves u :=
    insert_subset (mem_cluster.mpr ⟨l,e.desc⟩)
      (singleton_subset_iff.mpr (mem_cluster.mpr ⟨m,f.desc.trans p⟩))
  simpa [ne] using card_le_card t

lemma Phylo.small (h : N.Phylo) (d : N.OneParent) (k : N.leaves.card ≤ 1) : N.arcs = ∅ := by
  obtain ⟨x,l⟩ := h.toClean.leaves
  by_cases n : x = N.root
  · have e := tip_of_root h.toRooted (n ▸ l)
    exact congrArg Network.arcs e
  obtain ⟨u,e⟩ := h.parent (N.leaf_nodes l) n
  have := (h.big d e l).trans (card_le_card (filter_subset _ _))
  omega

lemma OneParent.cluster_pair (d : N.OneParent) (f : N.E u x) (g : N.E u y)
    (a : x ∈ N.leaves) (m : y ∈ N.leaves) (k : 2 ≤ (N.cluster N.leaves v).card)
    (s : x ∈ N.cluster N.leaves v) : y ∈ N.cluster N.leaves v := by
  have n : v ≠ x := by
    rintro rfl
    have q : N.cluster N.leaves v ⊆ {v} := fun _ j =>
      mem_singleton.mpr (leaf_stop a (mem_cluster.mp j).2).symm
    have t := k.trans (card_le_card q)
    simp at t
  exact mem_cluster.mpr ⟨m,(d.via f (mem_cluster.mp s).2 n).tail g⟩

def Together (N : Network) (p : Pair) :=
  p.1 ≠ p.2 ∧ p.1 ∈ N.leaves ∧ p.2 ∈ N.leaves ∧
  ∀ C ∈ N.deck N.leaves, 2 ≤ C.card → (p.1 ∈ C ↔ p.2 ∈ C)

lemma Phylo.together (h : N.Phylo) (d : N.OneParent) :
    N.Together p ↔ ∃ e, Slot b N p e := by
  constructor
  · rintro ⟨n,l,m,c⟩
    have pair {x y : ℕ} (hx : x ∈ N.leaves) (hy : y ∈ N.leaves) (ne : x ≠ y) :
        ∃ u, N.E u x := by
      refine h.parent (N.leaf_nodes hx) ?_
      intro e
      exact ne ((congrArg id e).trans (leaf_stop (e ▸ hx) (h.conn _ (N.leaf_nodes hy))))
    obtain ⟨u,f⟩ := pair l m n
    obtain ⟨v,g⟩ := pair m l n.symm
    have y := (c _ (cluster_deck Subset.rfl f.desc l) (h.big d f l)).mp
      (mem_cluster.mpr ⟨l,f.desc⟩)
    have x := (c _ (cluster_deck Subset.rfl g.desc m) (h.big d g m)).mpr
      (mem_cluster.mpr ⟨m,g.desc⟩)
    have uv := d.via g (mem_cluster.mp y).2 (fun z => f.not_leaf (z.symm ▸ m))
    have vu := d.via f (mem_cluster.mp x).2 (fun z => g.not_leaf (z.symm ▸ l))
    have eq : u = v := by
      by_contra ne
      exact h.acyc _ ((strict_of_ne uv ne).trans (strict_of_ne vu (Ne.symm ne)))
    exact ⟨_,n,l,m,u,v,h.leaf_column f l,h.leaf_column g m,.inl ⟨eq,rfl⟩⟩
  rintro ⟨e,n,l,m,u,v,a,c,alt⟩
  rcases alt with ⟨rfl,_⟩|⟨_,i,_⟩
  · have f := (parents_unique.mp a _).mpr rfl
    have g := (parents_unique.mp c _).mpr rfl
    refine ⟨n,l,m,?_⟩
    intro C q k
    obtain ⟨_,z,rfl⟩ := (mem_deck N.leaf_nodes).mp q
    exact ⟨d.cluster_pair f g l m k,d.cluster_pair g f m l k⟩
  have := d.bound u
  omega

lemma Phylo.one_pick (h : N.Phylo) (d : N.OneParent) (b : Bool) (p : Pair) :
    (advance b N p).OneParent := by
  obtain ⟨_,P,q,m⟩ := h.advance_display b p
  exact (show P.OneParent from fun _ _ _ f g =>
    d (q.below.edge f) (q.below.edge g)).moves m

lemma Phylo.drops (h : N.Phylo) (d : N.OneParent) (s : Slot b N p e) :
    (advance b N p).leaves = N.leaves.erase p.1 := by
  have l := s.legal.2.resolve_right (fun t => by have := d.bound e.2;omega)
  ext z
  refine ⟨fun m => mem_erase.mpr ⟨?_,h.sub b p m⟩,fun m =>
    s.keep h (mem_erase.mp m).2 (mem_erase.mp m).1⟩
  intro eq
  rw [(s.moves h).1.leaves,eq,←l.2] at m
  exact h.leaf_drop s.edge l.1 ((N.trim e).leaf_nodes m)

end
end Network
end LevelOneCover
