module

public import ExplicitCover.Represent
public import ExplicitCover.Sequences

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

lemma Represents.moved (g : Represents T G) (f : Represents (T.pick p) (G.pick p))
    (e : T.pick p ≠ T) : G.pick p ≠ G := by
  intro s
  have h := f.leaves
  rw [s,g.leaves,(Tree.step g.tree.2.2 e).2.2] at h
  exact Finset.notMem_erase _ _ (h ▸ Tree.support e |>.1)

lemma layered (g : Represents U G) (h : Represents V H) (d : Apart r G H)
    (l : ¬(p.1 ∈ U.leaves ∧ p.2 ∈ U.leaves)) (v : ¬(p.1 ∈ V.leaves ∧ p.2 ∈ V.leaves))
    (m : G.arcs ≠ ∅ ∨ H.arcs ≠ ∅) :
    (combine r G H).pick p = combine r G H ∧
      (Tree.fork U V).pick p = Tree.fork U V := by
  constructor
  · by_contra n
    have w : (p.1 ∈ G.leaves ∧ p.2 ∈ G.leaves) ∨ (p.1 ∈ H.leaves ∧ p.2 ∈ H.leaves) := by
      rcases m with a|a
      · exact d.within_left g.tree.1 h.tree.1 a n
      rw [combine_comm] at n
      exact (d.rev.within_left h.tree.1 g.tree.1 a n).symm
    rw [g.leaves,h.leaves] at w
    exact w.elim l v
  rcases fork_step U V p with a|⟨x,y,_,rfl,rfl,_⟩
  · rw [a,show U.pick p = U from Classical.byContradiction fun ne => l (Tree.support ne),
      show V.pick p = V from Classical.byContradiction fun ne => v (Tree.support ne)]
  exact (m.elim (fun q => q (g.end_iff.mpr ⟨_,rfl⟩))
    (fun q => q (h.end_iff.mpr ⟨_,rfl⟩))).elim

lemma tip_pair (d : Apart r (tip x) (tip y)) (p : Pair) :
    Represents ((Tree.fork (.tip x) (.tip y)).pick p) ((combine r (tip x) (tip y)).pick p) ∧
    (((Tree.fork (.tip x) (.tip y)).pick p) = Tree.fork (.tip x) (.tip y) →
      (combine r (tip x) (tip y)).pick p = combine r (tip x) (tip y)) := by
  have a : r ≠ x := d.ne.1
  have b : r ≠ y := d.ne.2.1
  have c : x ≠ y := d.ne.2.2
  have t : combine r (tip x) (tip y) = twig r x y := by simp [combine,tip,twig]
  rcases p with ⟨u,v⟩
  rw [Tree.pick,t]
  split
  · rename_i eq
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [twig_pick a b c]
      exact ⟨.tip _,by simp⟩
    rw [twig_swap,twig_pick b a c.symm]
    exact ⟨.tip _,by simp⟩
  rename_i f
  have m : (twig r x y).pick (u,v) = twig r x y := by
    apply pick_noop
    rw [twig_leaf a b]
    simp
    grind
  rw [m,← t]
  exact ⟨.fork (.tip _) (.tip _) d,fun _ => rfl⟩

lemma Represents.move (g : Represents T G) (p : Pair) :
    Represents (T.pick p) (G.pick p) ∧ (T.pick p = T → G.pick p = G) := by
  induction g with
  | tip x =>
    have e : (Network.tip x).pick p = Network.tip x := by
      apply pick_noop
      simp [tip_leaves]
      grind
    change Represents _ ((Network.tip x).pick p) ∧ _
    rw [e]
    exact ⟨.tip _,fun _ => e⟩
  | @fork U V r G H g h d l v =>
    have a := g.tree.1.1
    have b := h.tree.1.1
    have sub : Disjoint U.leaves V.leaves := by
      rw [← g.leaves,← h.leaves]
      exact d.sep.mono (fun _ e => (mem_leaf.mp e).1) (fun _ e => (mem_leaf.mp e).1)
    by_cases x : p.1 ∈ U.leaves ∧ p.2 ∈ U.leaves
    · have z := disjoint_left.mp sub x.1
      have w := disjoint_left.mp sub x.2
      rw [Tree.left_step z w,d.pick_left g.tree.1 h.tree.1 (by rwa [h.leaves]) (by rwa [h.leaves])]
      exact ⟨.fork l.1 h (d.sub (a.pick_nodes _) Subset.rfl),
        fun q => by rw [l.2 (Tree.fork.inj q).1]⟩
    by_cases y : p.1 ∈ V.leaves ∧ p.2 ∈ V.leaves
    · have z := disjoint_right.mp sub y.1
      have w := disjoint_right.mp sub y.2
      rw [Tree.right_step z w,combine_comm,
        d.rev.pick_left h.tree.1 g.tree.1 (by rwa [g.leaves]) (by rwa [g.leaves]),
        combine_comm r (H.pick p) G,combine_comm r H G]
      exact ⟨.fork g v.1 (d.sub Subset.rfl (b.pick_nodes _)),
        fun q => by rw [v.2 (Tree.fork.inj q).2]⟩
    by_cases m : G.arcs ≠ ∅ ∨ H.arcs ≠ ∅
    · obtain ⟨i,j⟩ := layered g h d x y m
      rw [i,j]
      exact ⟨.fork g h d,fun _ => rfl⟩
    push Not at m
    obtain ⟨u,rfl⟩ := g.end_iff.mp m.1
    obtain ⟨v,rfl⟩ := h.end_iff.mp m.2
    obtain rfl := g.leaf
    obtain rfl := h.leaf
    exact tip_pair d p

end
end Network
end Raw

end ExplicitCover
