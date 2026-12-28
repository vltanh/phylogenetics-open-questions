module

public import ReticulateTargets.Sprout

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


def expandArc (N T : Network) (u v r : ℕ) : Network :=
  ⟨N.root, N.arcs.filter fun e => if e.1 = v then T.E u r else T.E e.1 (remap v r e.2)⟩

lemma expand_edge :
    (N.expandArc T u v r).E x y ↔ N.E x y ∧ (if x = v then T.E u r else T.E x (remap v r y)) :=
  mem_filter

lemma expand_part (h : N.Rooted) (f : N.E u v) (c : N.Can v r)
    (part : (N.splice v r).Part T) :
    N.Part (N.expandArc T u v r) ∧ (N.expandArc T u v r).Moves T := by
  let D := N.expandArc T u v r
  have vn := f.nonroot h.toClean
  have vr := h.ne c.edge
  have uv := h.ne f
  have unique := parent_of_one (c.incoming.resolve_left vn) f
  have rt : T.root = N.root := by
    rw [part.below.1]
    simp [splice,remap,vn.symm]
  have rt' : D.root = T.root := rt.symm
  have sub : D.Below N := by
    refine ⟨rfl,?_⟩
    rintro ⟨x,y⟩ e
    exact (expand_edge.mp e).1
  have key : D.E u v ↔ T.E u r := by simp [D,expand_edge,uv,f,remap]
  have arm : D.E v r ↔ T.E u r := by simp [D,expand_edge,c.edge]
  have both : D.splice v r = T := by
    refine edge_ext (by simp [splice,D,expandArc,remap,vn.symm,rt]) ?_
    intro x y
    rw [splice_edge]
    constructor
    · rintro ⟨ne,w,e,rfl⟩
      simpa [ne] using (expand_edge.mp e).2
    intro e
    obtain ⟨ne,w,t,eq⟩ := splice_edge.mp (part.below.edge e)
    exact ⟨ne,w,expand_edge.mpr ⟨t,by simpa [ne,eq]⟩,eq⟩
  have has (x) (m : x ∈ D.nodes) (ne : x ≠ v) : x ∈ T.nodes := by
    rcases mem_nodes.mp m with e|⟨w,e⟩|⟨w,e⟩
    · rw [e,rt']; exact root_mem _
    · exact (show T.E x (remap v r w) from by simpa [ne] using (expand_edge.mp e).2).left
    by_cases q : w = v
    · subst w
      have eq := c.only (sub.edge e)
      subst x; exact (arm.mp e).right
    exact (show T.E w x from by simpa [q,remap,ne] using (expand_edge.mp e).2).right
  have present (m : v ∈ D.nodes) : T.E u r := by
    rcases mem_nodes.mp m with e|⟨w,e⟩|⟨w,e⟩
    · exact (vn e).elim
    · exact arm.mp (c.only (sub.edge e) ▸ e)
    exact key.mp ((parents_unique.mp unique w).mp (sub.edge e) ▸ e)
  have dr : D.Rooted := by
    apply (sub.clean h.toClean).rooted
    intro x m ne
    by_cases a : x = v
    · subst x; exact ⟨_,key.mpr (present m)⟩
    obtain ⟨w,e⟩ := part.reach.parent (has x m a) (by rwa [←rt'])
    rw [←both] at e
    rcases ((splice_edge' vr).mp e).2.2 with p|⟨p,rfl⟩
    · exact ⟨_,p⟩
    exact ⟨_,arm.mpr (present p.right)⟩
  have moves : D.Moves T := by
    by_cases a : v ∈ D.nodes
    · have dc : D.Can v r := by
        refine ⟨children_unique.mpr (fun z => ⟨fun e => c.only (sub.edge e),
          fun eq => eq.symm ▸ arm.mpr (present a)⟩),.inr ?_⟩
        exact in_one.mpr ⟨u,parents_unique.mpr fun w =>
          ⟨fun e => (parents_unique.mp unique w).mp (sub.edge e),
           fun eq => eq.symm ▸ key.mpr (present a)⟩⟩
      exact .single ⟨dr,v,r,dc,both.symm⟩
    have eq : D.splice v r = D := by
      refine edge_ext (by simp [splice,remap,show D.root ≠ v from Ne.symm vn]) ?_
      intro x y
      rw [splice_edge' vr]
      exact ⟨fun e => e.2.2.resolve_right (fun q => a q.1.right),fun e =>
        ⟨fun eq => a (eq ▸ e.left),fun eq => a (eq ▸ e.right),.inl e⟩⟩
    rw [←both,eq]
  refine ⟨⟨sub,dr,?_⟩,moves⟩
  rw [←moves.leaves,← c.leaves h]
  exact part.leaves

lemma Can.back_display (h : N.Rooted) (f : N.E u v) (c : N.Can v r)
    (d : (N.splice v r).Display M) : N.Display M := by
  obtain ⟨s,P,p,m⟩ := d
  obtain ⟨q,n⟩ := expand_part h f c p
  exact ⟨s,_,q,n.trans m⟩

lemma Part.back_display (p : N.Part P) (d : P.Display M) : N.Display M := by
  obtain ⟨s,Q,q,m⟩ := d
  exact ⟨s,Q,⟨⟨q.below.1.trans p.below.1,q.below.2.trans p.below.2⟩,
    q.reach,q.leaves.trans p.leaves⟩,m⟩

end
end Network
end ReticulateTargets
