module

public import LevelOneCover.Marks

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

lemma routing_of_parent (f : ℕ → ℕ)
    (hf : ∀ v, v ∈ N.nodes → v ≠ N.root → N.E (f v) v) :
    N.Routing (N.arcs.filter fun e => e.1 = f e.2) := by
  refine ⟨filter_subset _ _,?_⟩
  intro v hv ne
  exact ⟨f v,mem_filter.mpr ⟨hf _ hv ne,rfl⟩,fun _ g => (mem_filter.mp g).2⟩

lemma Routing.tree (s : N.Routing A) (h : N.Phylo) (d : Y ⊆ N.leaves)
    (n : Y.Nonempty) :
    N.TreeDisplay (N.prune A Y) ∧ (N.prune A Y).leaves = Y ∧
      (N.prune A Y).deck Y = N.hierarchy A Y := by
  obtain ⟨q,e⟩ := traced_core h.toClean s.1 (fun v m i => (s.2 v m i).exists) d n
  obtain ⟨m,k⟩ := normalize q.reach (card_le_card q.below.nodes)
  have o : (N.traced A Y).OneParent := by
    intro x z v f g
    have t := q.below.edge f
    exact (s.2 v t.right (t.nonroot h.toClean)).unique (traced_edge.mp f).1 (traced_edge.mp g).1
  exact ⟨⟨k,_,q,o,m⟩,m.leaves.trans e,
    (m.deck_eq (by rw [e])).trans (trace_deck s.1 d e)⟩

lemma TreeDisplay.single (t : N.TreeDisplay T) : T.OneParent := by
  obtain ⟨_,_,_,o,m⟩ := t
  exact o.moves m

lemma TreeDisplay.shows (d : N.TreeDisplay T) (h : N.Phylo) : N.Shows T := by
  refine ⟨h.display d.display,d.single,d.display.leaves,?_⟩
  obtain ⟨_,P,q,o,m⟩ := d
  obtain ⟨f,t,e⟩ := q.parent_rule o h.toRooted
  have s := routing_of_parent f t
  refine ⟨_,s,?_⟩
  change _ = T.deck T.leaves
  rw [m.leaves,m.deck_eq Subset.rfl,← trace_deck s.1 q.leaves (by rw [e]),e]

lemma Shows.rep (d : N.Shows T) (h : N.Phylo) :
    ∃ U, N.TreeDisplay U ∧ Current T T.leaves U := by
  obtain ⟨t,_,e,A,s,k⟩ := d
  obtain ⟨g,m,q⟩ := s.tree h e t.toClean.leaves
  exact ⟨_,g,h.display g.display,g.single,m,Subset.rfl,q.trans k⟩

lemma Phylo.any_tree (h : N.Phylo) (d : Y ⊆ N.leaves) (n : Y.Nonempty) :
    ∃ T, N.TreeDisplay T ∧ T.leaves = Y := by
  have pick : ∀ z, ∃ u, z ∈ N.nodes → z ≠ N.root → N.E u z := by
    intro z
    by_cases k : z ∈ N.nodes ∧ z ≠ N.root
    · obtain ⟨u,p⟩ := h.parent k.1 k.2
      exact ⟨u,fun _ _ => p⟩
    exact ⟨0,fun v m => (k ⟨v,m⟩).elim⟩
  choose f hf using pick
  have s := routing_of_parent f hf
  obtain ⟨u,e,_⟩ := s.tree h d n
  exact ⟨_,u,e⟩

lemma Phylo.tip (h : N.Phylo) (l : x ∈ N.leaves) : N.TreeDisplay (tip x) := by
  obtain ⟨U,d,e⟩ := h.any_tree (singleton_subset_iff.mpr l) (singleton_nonempty _)
  have q := (h.display d.display).small d.single (by simp [e])
  rwa [← empty_from_leaf q (show x ∈ U.leaves from by simp [e])]

lemma Current.result (a : Current T Y U) (c : Current T Y Q) (S : List Pair) :
    (advanceAll b U S).arcs = ∅ ↔ (advanceAll b Q S).arcs = ∅ := by
  induction S generalizing Y U Q with
  | nil => exact a.done.trans c.done.symm
  | cons p S ih => exact ih (a.step b p) (c.step b p)

lemma Phylo.shows_cover (h : N.Phylo) : FiniteOrchardCover b N ↔ Cover b N := by
  constructor
  · rintro ⟨F,r,z⟩
    exact ⟨F,r,fun _ d => z _ (d.shows h)⟩
  rintro ⟨F,r,z⟩
  refine ⟨F,r,?_⟩
  intro T d
  obtain ⟨U,t,c⟩ := d.rep h
  obtain ⟨S,m,e⟩ := z _ t
  have start : Current T T.leaves T := ⟨d.1,d.2.1,rfl,Subset.rfl,rfl⟩
  exact ⟨S,m,(c.result start S).mp e⟩

end
end Network
end LevelOneCover
