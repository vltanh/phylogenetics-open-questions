module

public import LevelOneCover.Frame

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool} {k : ℕ}

lemma Frame.project (f : Frame B H T U x) (s : Aligned b (B.fill x H) (T.fill x U))
    (n : B.arcs.card + H.arcs.card ≤ k) :
    Aligned b B T ∧ Aligned true H U := by
  induction k generalizing B H T U with
  | zero =>
    have q := f.tip_case (b := b) (card_eq_zero.mp (by omega)) (f.sub s)
    exact ⟨q.1.mp s,q.2⟩
  | succ k ih =>
    by_cases z : H.arcs = ∅
    · have q := f.tip_case (b := b) z (f.sub s)
      exact ⟨q.1.mp s,q.2⟩
    rcases f.ref.up f.top f.inner f.outside s z with ⟨p,e,a,m,d,r⟩|⟨p,e,a,r⟩
    · rw [f.out_case a m d] at r
      obtain ⟨l,o⟩ := ih (f.up a m d) r (by have := a.lt f.top;omega)
      exact ⟨l.cons f.top a,o⟩
    rw [f.in_case a] at r
    obtain ⟨l,o⟩ := ih (f.down p) r (by have := a.lt f.inner;omega)
    exact ⟨l,o.cons f.inner a⟩

lemma Frame.compose (f : Frame B H T U x) (u : Aligned b B T) (v : Aligned true H U) :
    Aligned b (B.fill x H) (T.fill x U) := by
  induction H using (measure fun X : Network => X.arcs.card).wf.induction generalizing U with
  | h H ih =>
    by_cases z : H.arcs = ∅
    · exact (f.tip_case z (v.sub f.inner f.second)).1.mpr u
    obtain ⟨p,e,a,r⟩ := v.peek f.inner z
    apply f.ref.step_in f.top f.inner f.outside a
    rw [f.in_case a]
    exact ih _ (a.lt f.inner) (f.down p) r

lemma Frame.parts (f : Frame B H T U x) :
    Aligned b (B.fill x H) (T.fill x U) ↔ Aligned b B T ∧ Aligned true H U :=
  ⟨fun s => f.project s le_rfl,fun s => f.compose s.1 s.2⟩

structure Skip (B H T : Network) (x : ℕ) : Prop where
  top : B.Phylo
  inner : H.Phylo
  target : T.Phylo
  ref : B.Link x H
  apart : Disjoint T.leaves H.leaves
  missing : x ∉ T.leaves
  outside : B.root ≠ x

namespace Skip

lemma up (f : Skip B H T x) (s : Slot b B p e) (m : p.1 ≠ x) (n : p.2 ≠ x) :
    Skip (advance b B p) H (advance b T p) x :=
  ⟨f.top.play b p,f.inner,f.target.play b p,f.ref.advance_top f.top m,
    f.apart.mono_left (f.target.sub b p),fun z => f.missing (f.target.sub b p z),
    s.root f.top f.ref.hole n m⟩

lemma down (f : Skip B H T x) (p : Pair) : Skip B (advance true H p) T x :=
  ⟨f.top,f.inner.play true p,f.target,f.ref.advance_bot f.inner,
    f.apart.mono_right (f.inner.sub true p),f.missing,f.outside⟩

lemma tip_case (f : Skip B H T x) (h : H.arcs = ∅) :
    Aligned b (B.fill x H) T ↔ Aligned b B T := by
  have k := f.ref
  have ne := disjoint_right.mp f.apart (show H.root ∈ H.leaves from by simp [empty_leaves h])
  rw [tip_of_empty h] at k ⊢
  exact k.end_skip f.top f.target f.missing ne

lemma project (f : Skip B H T x) (s : Aligned b (B.fill x H) T)
    (n : B.arcs.card + H.arcs.card ≤ k) : Aligned b B T := by
  induction k generalizing B H T with
  | zero => exact (f.tip_case (card_eq_zero.mp (by omega))).mp s
  | succ k ih =>
    by_cases z : H.arcs = ∅
    · exact (f.tip_case z).mp s
    rcases f.ref.up f.top f.inner f.outside s z with ⟨p,e,a,m,d,r⟩|⟨p,e,a,r⟩
    · exact (ih (f.up a m d) r (by have := a.lt f.top;omega)).cons f.top a
    rw [idle (.inl (disjoint_right.mp f.apart a.first))] at r
    exact ih (f.down p) r (by have := a.lt f.inner;omega)

lemma compose (f : Skip B H T x) (u : Aligned b B T) (v : Row true H S) :
    Aligned b (B.fill x H) T := by
  induction S generalizing H with
  | nil => exact (f.tip_case v.2.2).mpr u
  | cons p S ih =>
    obtain ⟨_,a⟩ := v.first
    apply f.ref.step_in f.top f.inner f.outside a
    rw [idle (.inl (disjoint_right.mp f.apart a.first))]
    exact ih (f.down p) (v.tail f.inner)

end Skip

end
end Network
end LevelOneCover
