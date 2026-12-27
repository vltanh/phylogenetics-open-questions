module

public import LevelOneCover.Bounds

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

lemma Phylo.pair (h : N.Phylo) (o : N.OneParent) (t : N.arcs ≠ ∅) :
    ∃ u x y, x ≠ y ∧ N.E u x ∧ N.E u y ∧ x ∈ N.leaves ∧ y ∈ N.leaves := by
  let A := N.nodes \ N.leaves
  obtain ⟨⟨u,v⟩,e⟩ := ne_empty_iff_nonempty.mp t
  have a : N.E u v := e
  obtain ⟨w,m,z⟩ := h.toClean.farthest (A := A) ⟨u,mem_sdiff.mpr ⟨a.left,a.not_leaf⟩⟩
  obtain ⟨n,k⟩ := mem_sdiff.mp m
  have p : N.outDegree w ≠ 0 := fun r => k (mem_leaf.mpr ⟨n,r⟩)
  obtain ⟨x,j⟩ := card_pos.mp (Nat.pos_of_ne_zero p)
  have f := mem_children.mp j
  obtain ⟨y,g,d⟩ := h.fork o f
  have l {q} (s : N.E w q) : q ∈ N.leaves :=
    by_contra fun r => z _ (mem_sdiff.mpr ⟨s.right,r⟩) s.path
  exact ⟨_,_,_,d,f,g,l f,l g⟩

lemma Phylo.cherries (h : N.Phylo) (n : x ≠ y) (f : N.E u x) (g : N.E u y)
    (a : x ∈ N.leaves) (c : y ∈ N.leaves) : Slot b N (x,y) (u,x) :=
  ⟨n,a,c,u,u,h.leaf_column f a,h.leaf_column g c,.inl ⟨rfl,rfl⟩⟩

lemma Current.keep_mask (c : Current N T.leaves T) (h : N.Phylo) (o : N.OneParent)
    (a : Slot b N p e) (d : p.1 ∈ T.leaves → p.2 ∈ T.leaves) :
    (advance b T p).leaves ⊆ (advance b N p).leaves := by
  intro v m
  have n := c.phylo.sub b p m
  refine h.keep (c.mask n) ?_
  intro eq
  subst v
  have q := (h.together o).mpr ⟨e,a⟩
  have t : Exposed (N.deck N.leaves) T.leaves p := by
    refine ⟨a.ne,n,d n,?_⟩
    intro C j z
    exact q.2.2.2 C j (z.trans (card_le_card inter_subset_left))
  obtain ⟨_,s⟩ := (c.phylo.together (b := b) c.tree).mp (c.exposed.mp t)
  rw [c.phylo.drops c.tree s] at m
  exact (mem_erase.mp m).1 rfl

lemma Current.follow (c : Current N T.leaves T) (h : N.Phylo) (o : N.OneParent)
    (a : Slot b N p e) (d : p.1 ∈ T.leaves → p.2 ∈ T.leaves) :
    Current (advance b N p) (advance b T p).leaves (advance b T p) := by
  have s := c.keep_mask h o a d
  have r := c.step b p
  refine ⟨r.phylo,r.tree,rfl,s,?_⟩
  rw [h.pick_deck o s,r.leaves,r.clusters]

lemma Current.reduce_tree (c : Current N T.leaves T) (h : N.Phylo) (o : N.OneParent) :
    Aligned b N T := by
  induction N using (measure fun M : Network => M.arcs.card).wf.induction generalizing T with
  | h N ih =>
    by_cases z : N.arcs = ∅
    · have row : Row b N [] := h.row trivial z
      have s := c.mask
      rw [empty_leaves z] at s
      exact row.align h c.phylo c.mask (c.phylo.small c.tree ((card_le_card s).trans (by simp)))
    have step {p e} (a : Slot b N p e) (d : p.1 ∈ T.leaves → p.2 ∈ T.leaves) :
        Aligned b N T :=
      (ih _ (a.lt h) (c.follow h o a d) (h.play b p) (h.one_pick o b p)).cons h a
    obtain ⟨u,x,y,n,f,g,m,k⟩ := h.pair o z
    by_cases l : x ∈ T.leaves
    · exact step (h.cherries n.symm g f k m) (fun _ => l)
    exact step (h.cherries n f g m k) (fun i => (l i).elim)

lemma Current.ready (c : Current M Y T) (h : N.Phylo) (g : M.Phylo) (o : M.OneParent)
    (a : effective b N S) (z : advanceAll b N S = M) : Aligned b N T := by
  induction S generalizing N T Y with
  | nil =>
    rw [advance_nil] at z
    subst N
    rw [←c.leaves] at c
    exact c.reduce_tree g o
  | cons p S ih =>
    rw [effective] at a
    obtain ⟨_,s⟩ := (advance_cases N p).resolve_left a.1
    exact (ih (c.step b p) (h.play b p) a.2 z).cons h s

lemma Phylo.realize (h : N.Phylo)
    (a : ∀ A ∈ N.routings, ∃ S, effective b N S ∧ advanceAll b N S = N.readout A N.leaves) :
    FiniteOrchardCover b N := by
  rw [h.shows_cover,h.mask_cover]
  intro A s Y m
  obtain ⟨S,t,z⟩ := a _ s
  have u : N.TreeDisplay (N.readout A N.leaves) := h.routed.mp
    (mem_biUnion.mpr ⟨_,s,mem_image.mpr ⟨_,mem_erase.mpr
    ⟨ne_empty_iff_nonempty.mpr h.toClean.leaves,mem_powerset.mpr Subset.rfl⟩,rfl⟩⟩)
  obtain ⟨_,r,q,_⟩ := (h.as_mask s m).1.ready h (h.display u.display) u.single t z
  exact ⟨_,r,q⟩

lemma Phylo.serves_tree (h : N.Phylo) (o : N.OneParent) (d : N.Shows T) : Aligned b N T := by
  obtain ⟨t,q,m,A,s,e⟩ := d
  have eq : A = N.arcs := by
    refine Subset.antisymm s.1 ?_
    rintro ⟨u,v⟩ f
    have g : N.E u v := f
    obtain ⟨w,a,_⟩ := s.2 v g.right (g.nonroot h.toClean)
    exact (o (s.1 a) g) ▸ a
  rw [eq] at e
  have c : Current N T.leaves T := ⟨t,q,rfl,m,e.symm⟩
  exact c.reduce_tree h o

lemma Phylo.tree_cover (h : N.Phylo) (o : N.OneParent) : FiniteOrchardCover b N :=
  h.shows_cover.mpr (h.all.mpr fun _ t => h.serves_tree o (t.shows h))

end
end Network
end LevelOneCover
