module

public import LevelOneCover.WideSurvival

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Phylo.degree (h : N.Phylo) (m : x ∈ N.nodes) :
    N.outDegree x = 1 ↔ 2 ≤ N.inDegree x := by
  refine ⟨fun t => ?_,h.hybrid x m⟩
  by_contra z
  obtain ⟨y,k⟩ := out_one.mp t
  apply h.normal _ y
  refine ⟨k,or_iff_not_imp_left.mpr fun n => ?_⟩
  obtain ⟨_,e⟩ := h.parent m n
  have := in_pos e
  omega

lemma phylo_of_degrees (h : N.Rooted)
    (f : ∀ v ∈ N.nodes, N.outDegree v = 1 ↔ 2 ≤ N.inDegree v) : N.Phylo := by
  refine ⟨h,?_,fun v m d => (f v m).mpr d⟩
  intro x y c
  have b := (f x c.edge.left).mp (out_one.mpr ⟨y,c.out⟩)
  rcases c.incoming with eq|e
  · rw [eq,indeg_zero.mpr h.root] at b
    contradiction
  omega

lemma Phylo.unit (h : N.Phylo) (l : x ∈ N.leaves) : N.inDegree x ≤ 1 := by
  have := h.degree (mem_leaf.mp l).1
  have := (mem_leaf.mp l).2
  omega

lemma Link.phylo (l : B.Link x H) (h : B.Phylo) (k : H.Phylo) :
    (B.fill x H).Phylo := by
  apply phylo_of_degrees (l.rooted h.toRooted k.toRooted)
  intro v hv
  rw [l.nodes,mem_union,mem_erase] at hv
  rcases hv with ⟨n,m⟩|m
  · rw [l.arity m n,inDegree,l.top_col m n]
    exact h.degree m
  rw [outDegree,l.row m,inDegree]
  by_cases e : v = H.root
  · subst v
    rw [l.root_col k.toClean]
    change H.outDegree H.root = 1 ↔ 2 ≤ B.inDegree x
    rw [k.degree m,indeg_zero.mpr k.root]
    have := h.unit l.hole
    omega
  rw [l.bottom_col m e]
  exact k.degree m

lemma Link.trees (l : B.Link x H) (b : B.Phylo) (h : H.Phylo) :
    (B.fill x H).TreeDisplay M ↔
    (B.TreeDisplay M ∧ x ∉ M.leaves) ∨
    ∃ T U, B.TreeDisplay T ∧ H.TreeDisplay U ∧ x ∈ T.leaves ∧ M = T.fill x U := by
  constructor
  · rintro ⟨s,P,q,o,m⟩
    rcases l.split_part b.toRooted h.toRooted q with ⟨t,n⟩|⟨T,U,t,u,k,rfl⟩
    · exact .inl ⟨⟨s,P,t,o,m⟩,by rwa [m.leaves]⟩
    obtain ⟨mt,st⟩ := normalize t.reach (le_refl _)
    obtain ⟨mu,su⟩ := normalize u.reach (le_refl _)
    have a := (l.top_sub t.below.nodes k).bottom_sub u.below.nodes
    obtain ⟨ct,cu⟩ := (a.one_iff u.reach.toClean).mp o
    have z := (a.move_bottom t.reach (ct.bound x) mu).trans
      ((a.after_bottom mu).move_top (mu.rooted u.reach) mt)
    have t' := b.display ⟨st,_,t,mt⟩
    have u' := h.display ⟨su,_,u,mu⟩
    have other := (((a.after_top mt).after_bottom mu).phylo t' u').normal
    exact .inr ⟨_,_,⟨st,_,t,ct,mt⟩,⟨su,_,u,cu,mu⟩,by rwa [mt.leaves],m.unique z s other⟩
  rintro (⟨⟨s,P,t,c,m⟩,n⟩|⟨T,U,t,u,k,rfl⟩)
  · exact ⟨s,_,l.skip t (by rwa [m.leaves] at n),c,m⟩
  have st := ((l.display t.display u.display k).phylo (b.display t.display)
    (h.display u.display)).normal
  obtain ⟨_,P,w,o,m⟩ := t
  obtain ⟨_,Q,y,d,z⟩ := u
  rw [m.leaves] at k
  have a := (l.top_sub w.below.nodes k).bottom_sub y.below.nodes
  exact ⟨st,_,l.build w y k,(a.one_iff y.reach.toClean).mpr ⟨o,d⟩,
    (a.move_bottom w.reach (o.bound x) z).trans ((a.after_bottom z).move_top (z.rooted y.reach) m)⟩

end
end Network
end LevelOneCover
