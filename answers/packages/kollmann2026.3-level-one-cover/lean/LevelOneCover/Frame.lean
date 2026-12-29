module

public import LevelOneCover.WideAction

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {b : Bool}

lemma Link.advance_top (l : B.Link x H) (h : B.Phylo) (n : p.1 ≠ x) :
    (advance b B p).Link x H :=
  l.top_sub (h.advance_display b p).nodes (h.keep l.hole n.symm)

lemma Link.advance_bot (l : B.Link x H) (k : H.Phylo) :
    B.Link x (advance b H p) := l.bottom_sub (k.advance_display b p).nodes

lemma Link.step_in (l : B.Link x H) (h : B.Phylo) (k : H.Phylo) (r : B.root ≠ x)
    (s : Slot true H p e) (a : Aligned b (B.fill x (advance true H p)) (advance b T p)) :
    Aligned b (B.fill x H) T := by
  have m : Inside b B x H := .inr (.inl r)
  apply Aligned.cons (l.phylo h k) ((l.lower_slot h k m s.first s.second s.ne).mpr s)
  rwa [l.lower_advance h k m s]

lemma Link.end_joint (l : B.Link x (tip y)) (q : T.Link x (tip y))
    (h : B.Phylo) (t : T.Phylo) :
    Aligned b (B.fill x (tip y)) (T.fill x (tip y)) ↔ Aligned b B T := by
  rw [l.end_fill,q.end_fill]
  let σ : Perm := Equiv.swap x y
  refine ⟨fun s => ?_,fun s => s.rename h t σ⟩
  simpa only [σ,ren_symm] using s.rename (h.ren σ) (t.ren σ) σ.symm

lemma Link.end_skip (l : B.Link x (tip y)) (h : B.Phylo) (t : T.Phylo)
    (a : x ∉ T.leaves) (c : y ∉ T.leaves) :
    Aligned b (B.fill x (tip y)) T ↔ Aligned b B T := by
  rw [l.end_fill]
  have f : ∀ v ∈ T.leaves, Equiv.swap x y v = v := fun _ m =>
    Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem m a) (ne_of_mem_of_not_mem m c)
  refine ⟨fun s => ?_,fun s => s.replace h t _ f⟩
  let σ : Perm := Equiv.swap x y
  have d := s.replace (h.ren σ) t σ.symm (by simpa [σ] using f)
  simpa only [σ,ren_symm] using d

structure Frame (B H T U : Network) (x : ℕ) : Prop where
  top : B.Phylo
  inner : H.Phylo
  first : T.Phylo
  second : U.Phylo
  single : U.OneParent
  ref : B.Link x H
  out : T.Link x U
  above : T.Link x H
  below : B.Link x U
  outside : B.root ≠ x

namespace Frame

lemma up (f : Frame B H T U x) (s : Slot b B p e) (m : p.1 ≠ x) (n : p.2 ≠ x) :
    Frame (advance b B p) H (advance b T p) U x :=
  ⟨f.top.play b p,f.inner,f.first.play b p,f.second,f.single,
    f.ref.advance_top f.top m,f.out.advance_top f.first m,f.above.advance_top f.first m,
    f.below.advance_top f.top m,s.root f.top f.ref.hole n m⟩

lemma down (f : Frame B H T U x) (p : Pair) :
    Frame B (advance true H p) T (advance true U p) x :=
  ⟨f.top,f.inner.play true p,f.first,f.second.play true p,f.second.one_pick f.single true p,
    f.ref.advance_bot f.inner,f.out.advance_bot f.second,f.above.advance_bot f.inner,
    f.below.advance_bot f.second,f.outside⟩

lemma in_case (f : Frame B H T U x) (s : Slot true H p e) :
    advance b (T.fill x U) p = T.fill x (advance true U p) :=
  f.out.inner_advance f.first f.second (.inr (.inr f.single))
    (disjoint_right.mp f.above.sep s.first) (disjoint_right.mp f.above.sep s.second)

lemma out_case (f : Frame B H T U x) (s : Slot b B p e) (m : p.1 ≠ x) (n : p.2 ≠ x) :
    advance b (T.fill x U) p = (advance b T p).fill x U :=
  f.out.outer_advance f.first f.second
    (disjoint_left.mp f.below.sep (mem_erase.mpr ⟨m,s.first⟩))
    (disjoint_left.mp f.below.sep (mem_erase.mpr ⟨n,s.second⟩)) m n

lemma sub (f : Frame B H T U x) (s : Aligned b (B.fill x H) (T.fill x U)) :
    U.leaves ⊆ H.leaves := by
  have a := s.sub (f.ref.phylo f.top f.inner) (f.out.phylo f.first f.second)
  rw [f.ref.leaves,f.out.leaves] at a
  exact fun _ m => (mem_union.mp (a (mem_union_right _ m))).resolve_left
    (disjoint_right.mp f.below.sep m)

lemma tip_case (f : Frame B H T U x) (h : H.arcs = ∅)
    (a : U.leaves ⊆ H.leaves) :
    (Aligned b (B.fill x H) (T.fill x U) ↔ Aligned b B T) ∧ Aligned true H U := by
  have c := card_le_card a
  rw [empty_leaves h,card_singleton] at c
  have e := f.second.small f.single c
  have k := f.ref
  have l := f.out
  have q := tip_of_empty h
  have g : U = tip H.root := by
    rw [tip_of_empty e]
    have z := a (show U.root ∈ U.leaves from by simp [empty_leaves e])
    rw [empty_leaves h,mem_singleton] at z
    rw [z]
  rw [q] at k
  rw [g] at l
  rw [g,q]
  exact ⟨k.end_joint l f.top f.first,[],(tip_binary _).phylo.row trivial rfl,rfl,rfl⟩

end Frame

end
end Network
end LevelOneCover
