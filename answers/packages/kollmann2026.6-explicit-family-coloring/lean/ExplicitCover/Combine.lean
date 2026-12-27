module

public import ExplicitCover.Twig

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

lemma Apart.ne (d : Apart r G H) : r ≠ G.root ∧ r ≠ H.root ∧ G.root ≠ H.root := by
  exact ⟨fun e => d.left (e ▸ root_mem G),fun e => d.right (e ▸ root_mem H),fun e =>
    disjoint_left.mp d.sep (root_mem G) (e ▸ root_mem H)⟩

lemma Apart.rev (d : Apart r G H) : Apart r H G := ⟨d.right,d.left,d.sep.symm⟩

lemma Apart.sub (d : Apart r G H) (l : P.nodes ⊆ G.nodes)
    (m : Q.nodes ⊆ H.nodes) : Apart r P Q :=
  ⟨fun a => d.left (l a),fun b => d.right (m b),d.sep.mono l m⟩

lemma combine_comm (r : ℕ) (G H : Network) : combine r G H = combine r H G := by
  refine Network.ext rfl ?_
  ext x
  simp [combine]
  tauto

lemma combine_nodes (r : ℕ) (G H : Network) :
    (combine r G H).nodes = insert r (G.nodes ∪ H.nodes) := by
  ext v
  simp [nodes,combine,exists_or]
  tauto

lemma twig_insert (_m : r ≠ x) (n : r ≠ y) (l : x ≠ y) (H : Network) :
    (twig r x y).fill y H = combine r (tip x) H := by
  refine Network.ext (remap_ne n) ?_
  simp [twig,tip,fill,remap,l,combine]

lemma combine_insert (m : r ≠ x) (a : x ∉ H.nodes) (G : Network) :
    (combine r (tip x) H).fill x G = combine r G H := by
  refine Network.ext (remap_ne m) ?_
  have ne : H.root ≠ x := by intro e; exact a (e ▸ root_mem _)
  have he : H.arcs.image (fun e => (e.1,remap x G.root e.2)) = H.arcs := by
    refine (Finset.image_congr (g := id) ?_).trans (by simp)
    intro i hi
    have u : H.E i.1 i.2 := hi
    have n : i.2 ≠ x := fun e => a (e ▸ u.right)
    simp [remap_ne n]
  simp only [fill,combine,tip,union_empty,image_union,image_insert,image_singleton,
    he,remap_ne ne]
  simp [remap,union_comm]

lemma link_twig (a : r ≠ x) (b : r ∉ H.nodes) (c : x ∉ H.nodes) :
    (twig r x H.root).Link H.root H := by
  have e : r ≠ H.root := fun he => b (he ▸ root_mem _)
  refine ⟨by rw [twig_leaf a e];simp,?_⟩
  intro u hu h
  rw [twig_nodes,mem_insert,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|k
  · exact (b h).elim
  · exact (c h).elim
  exact k

lemma stem (a : r ≠ x) (b : r ∉ H.nodes) (c : x ∉ H.nodes) (h : H.Tree) :
    (combine r (tip x) H).Tree ∧ (combine r (tip x) H).leaves = insert x H.leaves := by
  have e : r ≠ H.root := fun he => b (he ▸ root_mem _)
  have v : x ≠ H.root := fun he => c (he ▸ root_mem _)
  have u := link_twig a b c
  have t := twig_tree a e v
  rw [← twig_insert a e v]
  refine ⟨⟨u.binary t.1 h.1,?_⟩,?_⟩
  · rw [u.ret t.1 h.1,t.2,h.2,empty_union]
  rw [u.leaves,twig_leaf a e]
  ext z
  simp
  grind

lemma Apart.left_fresh (d : Apart r G H) : G.root ∉ H.nodes :=
  disjoint_left.mp d.sep (root_mem _)

lemma Apart.link (d : Apart r G H) (t : H.Tree) :
    (combine r (tip G.root) H).Link G.root G := by
  refine ⟨by rw [(stem d.ne.1 d.right d.left_fresh t).2];simp,?_⟩
  intro v hv hg
  rw [combine_nodes,tip_nodes,mem_insert,mem_union,mem_singleton] at hv
  rcases hv with rfl|e|h
  · exact (d.left hg).elim
  · exact e
  exact (disjoint_left.mp d.sep hg h).elim

lemma Apart.valid (d : Apart r G H) (g : G.Tree) (h : H.Tree) :
    (combine r G H).Tree ∧ (combine r G H).leaves = G.leaves ∪ H.leaves := by
  have l := d.link h
  have u := stem d.ne.1 d.right d.left_fresh h
  rw [← combine_insert d.ne.1 d.left_fresh]
  refine ⟨⟨l.binary u.1.1 g.1,?_⟩,?_⟩
  · rw [l.ret u.1.1 g.1,u.1.2,g.2,empty_union]
  rw [l.leaves,u.2,erase_insert (show G.root ∉ H.leaves from fun a =>
    d.left_fresh (mem_leaf.mp a).1),union_comm]

end
end Network
end Raw

end ExplicitCover
