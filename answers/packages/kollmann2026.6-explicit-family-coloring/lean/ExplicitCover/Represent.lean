module

public import ExplicitCover.CombineDisplay
public import ExplicitCover.Steps

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}

lemma Represents.tree (g : Represents T G) : G.Tree ∧ G.leaves = T.leaves ∧ T.labels.Nodup := by
  induction g with
  | tip x =>
    exact ⟨⟨tip_binary _,tip_ret _⟩,(tip_leaves x).trans (Tree.tip_leaves x).symm,
      List.nodup_singleton _⟩
  | @fork U V r G H _ _ d l w =>
    obtain ⟨g,h⟩ := d.valid l.1 w.1
    have sep := d.sep.mono (show G.leaves ⊆ G.nodes from fun u e => (mem_leaf.mp e).1)
      (show H.leaves ⊆ H.nodes from fun u e => (mem_leaf.mp e).1)
    rw [l.2.1,w.2.1] at sep h
    exact ⟨g,h.trans (Tree.fork_leaves ..).symm,Tree.nodup.mpr ⟨l.2.2,w.2.2,sep⟩⟩

lemma Represents.leaves (g : Represents T G) : G.leaves = T.leaves := g.tree.2.1

lemma Represents.fresh (t : T.labels.Nodup) (W : Finset ℕ) (d : Disjoint W T.leaves) :
    ∃ G : Network, Represents T G ∧ Disjoint W G.nodes := by
  induction T generalizing W with
  | tip x =>
    exact ⟨Network.tip x,.tip x,by rwa [tip_nodes,← Tree.tip_leaves]⟩
  | fork U V l f =>
    obtain ⟨a,b,c⟩ := Tree.nodup.mp t
    rw [Tree.fork_leaves,disjoint_union_right] at d
    obtain ⟨G,g,u⟩ := l a (W ∪ V.leaves) (disjoint_union_left.mpr ⟨d.1,c.symm⟩)
    obtain ⟨h,j⟩ := disjoint_union_left.mp u
    obtain ⟨H,v,z⟩ := f b (W ∪ G.nodes) (disjoint_union_left.mpr ⟨d.2,j.symm⟩)
    obtain ⟨o,e⟩ := disjoint_union_left.mp z
    obtain ⟨r,q⟩ := Infinite.exists_notMem_finset (W ∪ G.nodes ∪ H.nodes)
    simp only [mem_union,not_or] at q
    refine ⟨combine r G H,.fork g v ⟨q.1.2,q.2,e⟩,?_⟩
    rw [combine_nodes,disjoint_insert_right,disjoint_union_right]
    exact ⟨q.1.1,h,o⟩

lemma Represents.decorate (g : Represents T G) (e : T.restrict A = some U) :
    ∃ M, G.Display M ∧ Represents U M := by
  induction g generalizing U with
  | tip x =>
    rw [Tree.restrict] at e
    split at e
    · cases e; exact ⟨Network.tip x,(tip_binary x).display,.tip x⟩
    contradiction
  | @fork X Y r G H a b d l h =>
    rw [Tree.restrict] at e
    cases i : X.restrict A <;> cases j : Y.restrict A <;> simp [i,j] at e
    · subst U
      obtain ⟨Q,q,m⟩ := h j
      rw [combine_comm]
      exact ⟨Q,d.rev.only b.tree.1 a.tree.1 q,m⟩
    · subst U
      obtain ⟨P,p,m⟩ := l i
      exact ⟨P,d.only a.tree.1 b.tree.1 p,m⟩
    subst U
    obtain ⟨P,p,m⟩ := l i
    obtain ⟨Q,q,n⟩ := h j
    exact ⟨_,d.display a.tree.1 b.tree.1 p q,.fork m n (d.sub p.nodes q.nodes)⟩

lemma Represents.end_iff (g : Represents T G) :
    G.arcs = ∅ ↔ ∃ x, T = .tip x := by
  cases g with
  | tip x => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => rfl⟩
  | fork => simp [combine]

lemma Represents.leaf {x : ℕ} (g : Represents (.tip x) G) : G = Network.tip x := by
  cases g; rfl

end
end Network
end Raw

end ExplicitCover
