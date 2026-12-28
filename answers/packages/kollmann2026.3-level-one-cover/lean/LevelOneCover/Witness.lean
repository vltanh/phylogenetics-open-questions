module

public import LevelOneCover.Generate

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

def Yields (N : Network) (k : ℕ) :=
  ∀ T, N.TreeDisplay T → T.leaves.card ≤ k → CommonSurvives N T

variable {k : ℕ}

lemma yields_iff (b : N.Binary) : BoundedCover N k ↔ Yields N k := by
  constructor
  · intro f T d a
    exact (survives_iff b (d.tree b).1 d.display.leaves).mp (f _ (d.displays b) a)
  intro f T d a
  obtain ⟨U,m,q,e⟩ := d.representative b
  exact (survives_iff b d.1.1 d.2.1).mpr (q.transfer e (f _ m (by rwa [e])))

lemma Yields.compose (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (s : 1 ≤ k) (f : Yields B k) (g : Yields H k) : Yields (B.fill x H) k := by
  intro M d r
  rw [survives_reduced]
  rcases (l.tree_display b h).mp d with ⟨t,n⟩|⟨T,U,t,u,m,rfl⟩
  · obtain ⟨O,o,ro⟩ := survives_reduced.mp (f _ t r)
    obtain ⟨v,hv⟩ := h.clean.leaves
    obtain ⟨I,i,_⟩ := g _ (h.tip_display hv) (by simpa)
    have a := LevelOneCover.compose x h i o
    exact ⟨_,(a.full b h l).1,(a.skip_ok l b h t.display n true).mpr ro⟩
  have eq := (l.display t.display u.display m).count
  have p := card_pos.mpr (t.tree b).1.clean.leaves
  have q := card_pos.mpr (u.tree h).1.clean.leaves
  obtain ⟨O,o,ro⟩ := survives_reduced.mp (f _ t (by omega))
  obtain ⟨I,i,ri⟩ := survives_reduced.mp (g _ u (by omega))
  have a := LevelOneCover.compose x h i o
  refine ⟨_,(a.full b h l).1,?_⟩
  by_cases n : T.arcs = ∅
  · have e := empty_from_leaf n m
    rw [e,fill_tip]
    rw [e,reduced_tip] at ro
    exact (a.only_ok l b h u.display true).mpr ⟨ri,ro⟩
  exact (a.both_ok l b h t.display u.display m n true).mpr ⟨ro,ri⟩

lemma Yields.factor (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (s : 1 ≤ k) (f : Yields (B.fill x H) k) : Yields B k ∧ Yields H k := by
  constructor
  · intro T d r₀
    rw [survives_reduced]
    by_cases n : x ∉ T.leaves
    · obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.outer b h d n) r₀)
      obtain ⟨I,O,a⟩ := l.factor b h s
      exact ⟨O,(a.rows b h).2,(a.skip_ok l b h d.display n true).mp r⟩
    push Not at n
    obtain ⟨y,hy⟩ := h.clean.leaves
    have u := h.tip_display hy
    by_cases e : T.arcs = ∅
    · rw [empty_from_leaf e n]
      obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.inner b h u) (by simpa))
      obtain ⟨I,O,a⟩ := l.factor b h s
      exact ⟨O,(a.rows b h).2,(reduced_tip _).mpr
        ((a.only_ok l b h u.display true).mp r).2⟩
    obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.both b h d u n)
      (by rw [(l.display d.display u.display n).end_fill,ren_leaves,
        card_image_of_injective _ (Equiv.swap _ _).injective]; exact r₀))
    obtain ⟨I,O,a⟩ := l.factor b h s
    exact ⟨O,(a.rows b h).2,((a.both_ok l b h d.display u.display n e true).mp r).1⟩
  intro U d r₀
  obtain ⟨S,s,r⟩ := survives_reduced.mp (f _ (l.inner b h d) r₀)
  obtain ⟨I,O,a⟩ := l.factor b h s
  exact survives_reduced.mpr ⟨I,(a.rows b h).1,((a.only_ok l b h d.display true).mp r).1⟩

lemma bounded_parts (l : B.Link x H) (b : B.Binary) (h : H.Binary) (s : 1 ≤ k) :
    BoundedCover (B.fill x H) k ↔ BoundedCover B k ∧ BoundedCover H k := by
  rw [yields_iff (l.binary b h),yields_iff b,yields_iff h]
  exact ⟨Yields.factor l b h s,fun t => Yields.compose l b h s t.1 t.2⟩

end
end LevelOneCover
