module

public import LevelOneCover.Survival

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma Link.one_iff (l : B.Link x H) (c : H.Clean) :
    (B.fill x H).OneParent ↔ B.OneParent ∧ H.OneParent := by
  constructor
  · intro o
    refine ⟨?_,fun _ _ _ f g => o (fill_edge.mpr (Or.inr f)) (fill_edge.mpr (Or.inr g))⟩
    intro u v w f g
    exact o (fill_edge.mpr (Or.inl ⟨w,f,rfl⟩)) (fill_edge.mpr (Or.inl ⟨w,g,rfl⟩))
  rintro ⟨b,h⟩ u v w f g
  have free {a i j} (g : B.E a i) : ¬ H.E j (remap x H.root i) := by
    intro z
    by_cases n : i = x
    · rw [n,remap_same] at z;exact c.root _ z
    rw [remap_ne n] at z
    exact l.above g.right n z.right
  rcases fill_edge.mp f with ⟨i,a,rfl⟩|f
  · rcases fill_edge.mp g with ⟨j,d,k⟩|g
    · rw [l.remap_eq a.right,l.remap_eq d.right] at k
      exact b a ((Equiv.swap x H.root).injective k ▸ d)
    exact (free a g).elim
  rcases fill_edge.mp g with ⟨j,d,rfl⟩|g
  · exact (free d f).elim
  exact h f g

lemma Link.tree_display (l : B.Link x H) (b : B.Binary) (h : H.Binary) :
    (B.fill x H).TreeDisplay M ↔
    (B.TreeDisplay M ∧ x ∉ M.leaves) ∨
    ∃ T U, B.TreeDisplay T ∧ H.TreeDisplay U ∧ x ∈ T.leaves ∧ M = T.fill x U := by
  constructor
  · rintro ⟨s,P,q,o,m⟩
    rcases l.split_part b.rooted h.rooted q with ⟨t,n⟩|⟨T,U,t,u,k,rfl⟩
    · exact .inl ⟨⟨s,P,t,o,m⟩,by rwa [m.leaves]⟩
    obtain ⟨mt,st⟩ := normalize t.reach (le_refl _)
    obtain ⟨mu,su⟩ := normalize u.reach (le_refl _)
    have a := (l.top_sub t.below.nodes k).bottom_sub u.below.nodes
    obtain ⟨ct,cu⟩ := (a.one_iff u.reach.toClean).mp o
    have z := a.move (t.loose b) u.reach mt mu
    have t' := (mt.loose (t.loose b)).binary st
    have u' := (mu.loose (u.loose h)).binary su
    have other := (((a.after_top mt).after_bottom mu).binary t' u').stable
    exact .inr ⟨_,_,⟨st,_,t,ct,mt⟩,⟨su,_,u,cu,mu⟩,by rwa [mt.leaves],m.unique z s other⟩
  rintro (⟨⟨s,P,t,c,m⟩,n⟩|⟨T,U,t,u,k,rfl⟩)
  · exact ⟨s,_,l.skip t (by rwa [m.leaves] at n),c,m⟩
  have st := (l.build_display b h t.display u.display k).1
  obtain ⟨_,P,w,o,m⟩ := t
  obtain ⟨_,Q,y,d,z⟩ := u
  rw [m.leaves] at k
  have a := (l.top_sub w.below.nodes k).bottom_sub y.below.nodes
  exact ⟨st,_,l.build w y k,(a.one_iff y.reach.toClean).mpr ⟨o,d⟩,a.move (w.loose b) y.reach m z⟩

lemma Binary.tip_display (h : N.Binary) (l : x ∈ N.leaves) :
    N.TreeDisplay (tip x) := by
  obtain ⟨U,d,e⟩ := h.any_display (singleton_subset_iff.mpr l) (singleton_nonempty _)
  have q := (d.tree h).small (by simp [e])
  rwa [← empty_from_leaf q (show x ∈ U.leaves from by simp [e])]

lemma Link.inner (l : B.Link x H) (b : B.Binary) (h : H.Binary) (d : H.TreeDisplay T) :
    (B.fill x H).TreeDisplay T :=
  (l.tree_display b h).mpr (.inr ⟨_,_,b.tip_display l.hole,d,by simp,(fill_tip _ _).symm⟩)

lemma Link.outer (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (d : B.TreeDisplay T) (n : x ∉ T.leaves) : (B.fill x H).TreeDisplay T :=
  (l.tree_display b h).mpr (.inl ⟨d,n⟩)

lemma Link.both (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (d : B.TreeDisplay T) (k : H.TreeDisplay U) (m : x ∈ T.leaves) :
    (B.fill x H).TreeDisplay (T.fill x U) :=
  (l.tree_display b h).mpr (.inr ⟨_,_,d,k,m,rfl⟩)

end
end Network
end LevelOneCover
