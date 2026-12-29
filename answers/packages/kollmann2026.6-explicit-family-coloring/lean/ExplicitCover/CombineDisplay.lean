module

public import ExplicitCover.Combine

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

lemma twig_swap (r x y : ℕ) : twig r x y = twig r y x :=
  Network.ext rfl (pair_comm ..)

lemma Apart.stemmed (d : Apart r G H) (h : H.Tree) (q : H.Display Q) :
    (combine r (tip G.root) H).Display (combine r (tip G.root) Q) := by
  have l := link_twig d.ne.1 d.right d.left_fresh
  have t := twig_binary d.ne.1 d.ne.2.1 d.ne.2.2
  have a := l.build_display t h.1 t.display q l.hole
  rwa [twig_insert d.ne.1 d.ne.2.1 d.ne.2.2,twig_insert d.ne.1 d.ne.2.1 d.ne.2.2] at a

lemma Apart.display (d : Apart r G H) (g : G.Tree) (h : H.Tree)
    (p : G.Display P) (q : H.Display Q) :
    (combine r G H).Display (combine r P Q) := by
  have a := d.link h
  have b := stem d.ne.1 d.right d.left_fresh h
  have k := stem d.ne.1 (fun v => d.right (q.nodes v)) (fun v => d.left_fresh (q.nodes v))
      ⟨q.binary h.1,subset_empty.mp (by rw [← h.2];exact q.ret h.1)⟩
  have m := a.build_display b.1.1 g.1 (d.stemmed h q) p
    (by rw [k.2];exact mem_insert_self ..)
  rwa [combine_insert d.ne.1 d.left_fresh,
    combine_insert d.ne.1 (fun v => d.left_fresh (q.nodes v))] at m

lemma Apart.only (d : Apart r G H) (g : G.Tree) (h : H.Tree)
    (p : G.Display P) : (combine r G H).Display P := by
  have l := link_twig d.ne.1 d.right d.left_fresh
  have t : (twig r G.root H.root).Display (tip G.root) := by
    rw [twig_swap];exact twig_skip d.ne.2.1 d.ne.1 d.ne.2.2.symm
  have m := l.skip_display t (by rw [tip_leaves,mem_singleton];exact d.ne.2.2.symm)
  rw [twig_insert d.ne.1 d.ne.2.1 d.ne.2.2] at m
  have q := (d.link h).build_display (stem d.ne.1 d.right d.left_fresh h).1.1 g.1
    m p (by rw [tip_leaves];simp)
  rwa [combine_insert d.ne.1 d.left_fresh,fill_tip] at q

lemma Apart.pick_left (d : Apart r G H) (g : G.Tree) (h : H.Tree)
    (a : p.1 ∉ H.leaves) (b : p.2 ∉ H.leaves) :
    (combine r G H).pick p = combine r (G.pick p) H := by
  have m := stem d.ne.1 d.right d.left_fresh h
  have e : (combine r (tip G.root) H).leaves.erase G.root = H.leaves := by
    rw [m.2,erase_insert (show G.root ∉ H.leaves from fun a =>
      d.left_fresh (mem_leaf.mp a).1)]
  have q := (d.link h).lower_pick m.1.1 g.1 (p := p) (by rwa [e]) (by rwa [e])
  rwa [combine_insert d.ne.1 d.left_fresh,combine_insert d.ne.1 d.left_fresh] at q

lemma Apart.within_left (d : Apart r G H) (g : G.Tree) (h : H.Tree)
    (n : G.arcs ≠ ∅) (a : (combine r G H).pick p ≠ combine r G H) :
    (p.1 ∈ G.leaves ∧ p.2 ∈ G.leaves) ∨ (p.1 ∈ H.leaves ∧ p.2 ∈ H.leaves) := by
  have m := stem d.ne.1 d.right d.left_fresh h
  rw [← combine_insert d.ne.1 d.left_fresh] at a
  obtain ⟨_,w⟩ := (pick_cases _ _).resolve_left a
  have z := (d.link h).action m.1.1 g.1 n w
  rw [m.2,erase_insert (show G.root ∉ H.leaves from fun a =>
    d.left_fresh (mem_leaf.mp a).1)] at z
  exact z.symm

end
end Network
end Raw

end ExplicitCover
