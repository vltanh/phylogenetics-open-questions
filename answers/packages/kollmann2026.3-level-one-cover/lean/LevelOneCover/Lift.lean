module

public import LevelOneCover.Attach

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {B H T U : Network} {a b c x y z : ℕ}

lemma Link.bottom_sub (h : B.Link x H) (hs : U.nodes ⊆ H.nodes) : B.Link x U :=
  ⟨h.hole,fun _ hv vw => h.apart _ hv (hs vw)⟩

lemma Link.top_sub (h : B.Link x H) (hs : T.nodes ⊆ B.nodes) (hx : x ∈ T.leaves) :
    T.Link x H := ⟨hx,fun _ hv => h.apart _ (hs hv)⟩

lemma Link.after_top (h : B.Link x H) (m : B.Moves T) : T.Link x H :=
  h.top_sub m.nodes_sub (by rw [m.leaves]; exact h.hole)

lemma Link.after_bottom (h : B.Link x H) (m : H.Moves U) : B.Link x U :=
  h.bottom_sub m.nodes_sub

lemma Link.top_can (h : B.Link x H) (k : B.Can a b) :
    (B.fill x H).Can a (remap x H.root b) := by
  have na := h.not_tail k.edge
  have ha := k.edge.left
  refine ⟨by rw [h.other_row ha na,k.out,image_singleton],?_⟩
  rcases k.incoming with e|e
  · exact .inl (by subst a; exact (remap_ne na).symm)
  exact .inr (by rw [inDegree,h.top_col ha na]; exact e)

lemma Link.bottom_can (h : B.Link x H) (bl : B.Rooted) (d : B.inDegree x ≤ 1)
    (hc : H.Rooted) (k : H.Can a b) :
    (B.fill x H).Can a b := by
  have ha := k.edge.left
  refine ⟨(h.row ha).trans k.out,?_⟩
  by_cases e : a = H.root
  · subst a
    by_cases f : B.root = x
    · left; simp [fill,f]
    right
    rw [inDegree,h.root_col hc.toClean]
    obtain ⟨u,hu⟩ := bl.parent (mem_leaf.mp h.hole).1 (Ne.symm f)
    exact d.antisymm (in_pos hu)
  right
  rw [inDegree,h.bottom_col ha e]
  exact k.incoming.resolve_left e

lemma Link.splice_top (h : B.Link x H) (k : B.Can a b) :
    (B.fill x H).splice a (remap x H.root b) = (B.splice a b).fill x H := by
  have na := h.not_tail k.edge
  have ra := h.outside k.edge.left na
  have co (z) : remap a (remap x H.root b) (remap x H.root z) =
      remap x H.root (remap a b z) := by
    by_cases e : z = x
    · subst z; rw [remap_same,remap_ne ra,remap_ne na.symm,remap_same]
    by_cases f : z = a
    · subst z; rw [remap_ne e,remap_same,remap_same]
    rw [remap_ne e,remap_ne f,remap_ne f,remap_ne e]
  refine edge_ext (co _) ?_
  intro u v
  rw [splice_edge,fill_edge]
  constructor
  · rintro ⟨ne,w,hw,rfl⟩
    rcases fill_edge.mp hw with ⟨z,hz,rfl⟩|he
    · exact .inl ⟨_,splice_edge.mpr ⟨ne,z,hz,rfl⟩,(co z).symm⟩
    have wa : w ≠ a := fun e => h.free k.edge (e ▸ he.right)
    right; rwa [remap_ne wa]
  rintro (⟨w,hw,rfl⟩|he)
  · obtain ⟨ne,z,hz,rfl⟩ := splice_edge.mp hw
    exact ⟨ne,_,fill_edge.mpr (.inl ⟨z,hz,rfl⟩),co z⟩
  have ua : u ≠ a := fun e => h.free k.edge (e ▸ he.left)
  have va : v ≠ a := fun e => h.free k.edge (e ▸ he.right)
  exact ⟨ua,v,fill_edge.mpr (.inr he),remap_ne va⟩

lemma Link.splice_bottom (h : B.Link x H) (k : H.Can a b) :
    (B.fill x H).splice a b = B.fill x (H.splice a b) := by
  have co (z) (hz : z ∈ B.nodes) : remap a b (remap x H.root z) =
      remap x (H.splice a b).root z := by
    by_cases e : z = x
    · subst z; rw [remap_same,remap_same]; rfl
    have he : z ≠ a := fun ha => h.above hz e (ha.symm ▸ k.edge.left)
    rw [remap_ne e,remap_ne he,remap_ne e]
  refine edge_ext (co _ (root_mem B)) ?_
  intro u v
  rw [splice_edge, fill_edge]
  constructor
  · rintro ⟨ne,w,hw,rfl⟩
    rcases fill_edge.mp hw with ⟨z,hz,rfl⟩|he
    · exact .inl ⟨_,hz,(co z hz.right).symm⟩
    exact .inr (splice_edge.mpr ⟨ne,_,he,rfl⟩)
  rintro (⟨w,hw,rfl⟩|he)
  · have ne : u ≠ a := fun e => h.free hw (e.symm ▸ k.edge.left)
    exact ⟨ne,_,fill_edge.mpr (.inl ⟨w,hw,rfl⟩),co w hw.right⟩
  obtain ⟨ne,w,hw,rfl⟩ := splice_edge.mp he
  exact ⟨ne,w,fill_edge.mpr (.inr hw),rfl⟩

lemma Link.move_top (h : B.Link x H) (hc : H.Rooted) (m : B.Moves T) :
    (B.fill x H).Moves (T.fill x H) := by
  induction m with
  | refl => exact .refl
  | tail m e ih =>
    obtain ⟨bt,a,b,k,rfl⟩ := e
    have link := h.after_top m
    rw [← link.splice_top k]
    exact ih.tail ((link.top_can k).step (link.rooted bt hc))

lemma Link.move_bottom (h : B.Link x H) (bl : B.Rooted) (d : B.inDegree x ≤ 1)
    (m : H.Moves U) :
    (B.fill x H).Moves (B.fill x U) := by
  induction m with
  | refl => exact .refl
  | tail m e ih =>
    obtain ⟨ht,a,b,k,rfl⟩ := e
    have link := h.after_bottom m
    rw [← link.splice_bottom k]
    exact ih.tail ((link.bottom_can bl d ht k).step (link.rooted bl ht))

lemma Link.move (h : B.Link x H) (bl : B.Loose) (hc : H.Rooted) (mt : B.Moves T)
    (mu : H.Moves U) : (B.fill x H).Moves (T.fill x U) :=
  (h.move_bottom bl.toRooted (bl.leaf x h.hole) mu).trans ((h.after_bottom mu).move_top (mu.rooted hc) mt)

end
end Network
end LevelOneCover
