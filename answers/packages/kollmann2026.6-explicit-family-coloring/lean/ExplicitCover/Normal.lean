module

public import ExplicitCover.Reduction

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

lemma Link.tree_child (h : B.Link x H) (b : B.TreeChild) (g : H.TreeChild) :
    (B.fill x H).TreeChild := by
  refine ⟨h.binary b.1 g.1,?_⟩
  intro v hv n
  rw [h.nodes,mem_union,mem_erase] at hv
  rcases hv with ⟨ne,m⟩|m
  · obtain ⟨w,hw,hi⟩ := b.2 _ m (by rwa [← h.arity m ne])
    refine ⟨_,by rw [h.other_row m ne]; exact mem_image_of_mem _ hw,?_⟩
    rw [inDegree]
    by_cases f : w = x
    · subst w
      rw [remap_same,h.root_col g.1.clean]
      exact hi
    rw [remap_ne f,h.top_col (mem_children.mp hw).right f]
    exact hi
  have nv : H.outDegree v ≠ 0 := by rw [outDegree,h.row m] at n;exact n
  obtain ⟨w,hw,hi⟩ := g.2 _ m nv
  have u := mem_children.mp hw
  have d : w ≠ H.root := fun z => g.1.clean.root _ (z ▸ u)
  exact ⟨w,mem_children.mpr ((h.edge m).mpr u),by rw [inDegree,h.bottom_col u.right d];exact hi⟩

lemma shortcut_ret (b : B.Binary) (a : B.E x y)
    (p : TransGen (arcRel (B.arcs.erase (x,y))) x y) : y ∈ B.reticulations := by
  have k := b.degree a.right (fun e => b.clean.root _ (e ▸ a))
  refine mem_ret.mpr ⟨a.right,k.resolve_left ?_ |>.1⟩
  intro u
  have z := parent_of_one u.1 a
  cases p with
  | single e => exact (mem_erase.mp e).1 rfl
  | tail _ e =>
    have eq := (parents_unique.mp z _).mp (mem_erase.mp e).2
    exact (mem_erase.mp e).1 (by rw [eq])

lemma Link.before_erase (h : B.Link x H) (e : Arc) {a b : ℕ}
    (p : TransGen (arcRel ((B.fill x H).arcs.erase e)) a b) (m : b ∉ H.nodes) :
    TransGen (arcRel (B.arcs.erase e)) a b := by
  have edge {v w : ℕ} (c : arcRel ((B.fill x H).arcs.erase e) v w) (n : w ∉ H.nodes) :
      arcRel (B.arcs.erase e) v w ∧ v ∉ H.nodes := by
    obtain ⟨q,z⟩ := mem_erase.mp c
    obtain ⟨t,o⟩ := h.top_edge n z
    exact ⟨mem_erase.mpr ⟨q,t⟩,o⟩
  induction p with
  | single c => exact .single (edge c m).1
  | tail _ c ih => exact (ih (edge c m).2).tail (edge c m).1

lemma Link.normal (h : B.Link x H) (b : B.Normal) (g : H.Tree) :
    (B.fill x H).Normal := by
  refine ⟨h.tree_child b.1 (tree_tc g),?_⟩
  rintro ⟨u,v⟩ e p
  have r := shortcut_ret (h.binary b.1.1 g.1) e p
  rw [h.ret b.1.1 g.1,g.2,union_empty] at r
  obtain ⟨m,w⟩ := mem_ret.mp r
  have n : v ≠ x := by
    rintro rfl
    have := b.1.1.loose.leaf _ h.hole
    omega
  have q := h.above m n
  exact b.2 _ (h.top_edge q e).1 (h.before_erase _ p q)

lemma tree_normal (g : G.Tree) : G.Normal := by
  refine ⟨tree_tc g,?_⟩
  rintro ⟨u,v⟩ e p
  exact notMem_empty _ (g.2 ▸ shortcut_ret g.1 e p)

end
end Network
end Raw

end ExplicitCover
