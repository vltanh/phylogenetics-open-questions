module

public import LevelOneCover.Division

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma survives_reduced :
    CommonSurvives N T ↔ ∃ S, MinimalReduction N S ∧ Reduced N T S true := by
  simp [CommonSurvives, Reduced]

lemma UniversalSurvival.compose (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (f : UniversalSurvival B) (g : UniversalSurvival H) : UniversalSurvival (B.fill x H) := by
  intro M d
  rw [survives_reduced]
  rcases (l.tree_display b h).mp d with ⟨t,n⟩|⟨T,U,t,u,m,rfl⟩
  · obtain ⟨O,o,ro⟩ := survives_reduced.mp (f _ t)
    obtain ⟨v,hv⟩ := h.clean.leaves
    obtain ⟨I,i,_⟩ := g _ (h.tip_display hv)
    have a := LevelOneCover.compose x h i o
    exact ⟨_,(a.full b h l).1,(a.skip_ok l b h t.display n true).mpr ro⟩
  obtain ⟨O,o,ro⟩ := survives_reduced.mp (f _ t)
  obtain ⟨I,i,ri⟩ := survives_reduced.mp (g _ u)
  have a := LevelOneCover.compose x h i o
  refine ⟨_,(a.full b h l).1,?_⟩
  by_cases n : T.arcs = ∅
  · have e := empty_from_leaf n m
    rw [e,fill_tip]
    rw [e,reduced_tip] at ro
    exact (a.only_ok l b h u.display true).mpr ⟨ri,ro⟩
  exact (a.both_ok l b h t.display u.display m n true).mpr ⟨ro,ri⟩

lemma UniversalSurvival.factor (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (f : UniversalSurvival (B.fill x H)) : UniversalSurvival B ∧ UniversalSurvival H := by
  constructor
  · intro T d
    rw [survives_reduced]
    by_cases n : x ∉ T.leaves
    · obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.outer b h d n))
      obtain ⟨I,O,a⟩ := l.factor b h s
      exact ⟨O,(a.rows b h).2,(a.skip_ok l b h d.display n true).mp r⟩
    push Not at n
    obtain ⟨y,hy⟩ := h.clean.leaves
    have u := h.tip_display hy
    by_cases e : T.arcs = ∅
    · rw [empty_from_leaf e n]
      obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.inner b h u))
      obtain ⟨I,O,a⟩ := l.factor b h s
      exact ⟨O,(a.rows b h).2,(reduced_tip _).mpr
        ((a.only_ok l b h u.display true).mp r).2⟩
    obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.both b h d u n))
    obtain ⟨I,O,a⟩ := l.factor b h s
    exact ⟨O,(a.rows b h).2,((a.both_ok l b h d.display u.display n e true).mp r).1⟩
  intro U d
  obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.inner b h d))
  obtain ⟨I,O,a⟩ := l.factor b h s
  exact survives_reduced.mpr ⟨I,(a.rows b h).1,((a.only_ok l b h d.display true).mp r).1⟩

lemma finite_parts (l : B.Link x H) (b : B.Binary) (h : H.Binary) :
    FiniteCover (B.fill x H) ↔ FiniteCover B ∧ FiniteCover H := by
  rw [universal_iff (l.binary b h),universal_iff b,universal_iff h]
  exact ⟨UniversalSurvival.factor l b h,fun t => UniversalSurvival.compose l b h t.1 t.2⟩

def TripleObstruction (N : Network) :=
  ∃ T, N.TreeDisplay T ∧ T.leaves.card = 3 ∧
    ∀ S, MinimalReduction N S → ¬Reduced N T S false

lemma TripleObstruction.below (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (f : TripleObstruction H) : TripleObstruction (B.fill x H) := by
  obtain ⟨U,d,c,z⟩ := f
  refine ⟨_,l.inner b h d,c,?_⟩
  intro S s r
  obtain ⟨I,O,a⟩ := l.factor b h s
  exact z I (a.rows b h).1 ((a.only_ok l b h d.display false).mp r).1

lemma TripleObstruction.above (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (f : TripleObstruction B) : TripleObstruction (B.fill x H) := by
  obtain ⟨T,d,c,z⟩ := f
  by_cases n : x ∉ T.leaves
  · refine ⟨_,l.outer b h d n,c,?_⟩
    intro S s r
    obtain ⟨I,O,a⟩ := l.factor b h s
    exact z O (a.rows b h).2 ((a.skip_ok l b h d.display n false).mp r)
  push Not at n
  obtain ⟨y,hy⟩ := h.clean.leaves
  have u := h.tip_display hy
  have e : T.arcs ≠ ∅ := by
    intro k
    rw [empty_leaves k,card_singleton] at c
    contradiction
  refine ⟨_,l.both b h d u n,?_,?_⟩
  · rw [(l.display d.display u.display n).end_fill,ren_leaves,
      card_image_of_injective _ (Equiv.swap _ _).injective,c]
  intro S s r
  obtain ⟨I,O,a⟩ := l.factor b h s
  exact z O (a.rows b h).2 ((a.both_ok l b h d.display u.display n e false).mp r).1

end
end LevelOneCover
