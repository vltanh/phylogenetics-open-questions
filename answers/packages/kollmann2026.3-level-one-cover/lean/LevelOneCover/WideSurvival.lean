module

public import LevelOneCover.WideRename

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

lemma tip_advance (b : Bool) (x : ℕ) (p : Pair) : advance b (tip x) p = tip x := by
  apply idle
  simp
  grind

lemma tip_walk (b : Bool) (x : ℕ) (S : List Pair) : advanceAll b (tip x) S = tip x := by
  induction S with
  | nil => rfl
  | cons p S ih => rw [advance_cons,tip_advance,ih]

lemma Phylo.interchange (h : N.Phylo) (a : x ∈ N.leaves) (b : y ∈ N.leaves)
    (f : N.E u x) (g : N.E u y) : N.ren (Equiv.swap x y) = N := by
  refine ren_ext _ (Equiv.swap_apply_of_ne_of_ne (f.nonroot h.toClean).symm
    (g.nonroot h.toClean).symm) ?_
  intro v w
  by_cases e : v = x
  · subst v
    rw [Equiv.swap_apply_left]
    exact iff_of_false (outdeg_zero.mp (mem_leaf.mp b).2 _)
      (outdeg_zero.mp (mem_leaf.mp a).2 _)
  by_cases d : v = y
  · subst v
    rw [Equiv.swap_apply_right]
    exact iff_of_false (outdeg_zero.mp (mem_leaf.mp a).2 _)
      (outdeg_zero.mp (mem_leaf.mp b).2 _)
  rw [Equiv.swap_apply_of_ne_of_ne e d]
  have same := (parents_unique.mp (h.leaf_column f a) v).trans
    (parents_unique.mp (h.leaf_column g b) v).symm
  by_cases m : w = x
  · subst w;rw [Equiv.swap_apply_left];exact same.symm
  by_cases n : w = y
  · subst w;rw [Equiv.swap_apply_right];exact same
  rw [Equiv.swap_apply_of_ne_of_ne m n]

lemma Row.designate (h : N.Phylo) (s : Row b N S) (l : x ∈ N.leaves) :
    ∃ I, Row b N I ∧ (advanceAll b N I).root = x := by
  induction S generalizing N x with
  | nil => exact ⟨[],s,empty_root s.2.2 l⟩
  | cons p S ih =>
    obtain ⟨e,k⟩ := s.first
    have next := s.tail h
    by_cases d : x ∈ (advance b N p).leaves
    · obtain ⟨I,i,w⟩ := ih (h.play b p) next d
      exact ⟨p::I,i.cons h (k.changes h),w⟩
    have eq : x = p.1 := by_contra fun n => d (k.keep h l n)
    subst x
    obtain ⟨u,v,f,g,c⟩ := k.bases
    rcases c with ⟨rfl,rfl⟩|⟨_,r,_,_,rfl⟩
    · have swap := h.interchange k.first k.second ((parents_unique.mp f _).mpr rfl)
        ((parents_unique.mp g _).mpr rfl)
      obtain ⟨I,i,w⟩ := ih (h.play b p) next (k.keep h k.second k.ne.symm)
      have row := (i.cons h (k.changes h)).rename h (Equiv.swap p.1 p.2)
      have eq := h.walk_ren (b := b) (Equiv.swap p.1 p.2) (p::I)
      rw [swap] at row eq
      refine ⟨_,row,?_⟩
      change (advanceAll b (advance b N p) I).root = p.2 at w
      rw [eq,ren_root,advance_cons,w,Equiv.swap_apply_right]
    exfalso
    apply d
    rw [(k.moves h).1.leaves]
    exact trim_leaf_keep k.first fun e => ((parents_unique.mp f _).mpr rfl).not_leaf (e.symm ▸ k.first)

lemma Row.lost (h : N.Phylo) (t : T.Phylo) (s : Row b N S)
    (hit : (advanceAll b T S).arcs = ∅) (active : T.arcs ≠ ∅) :
    T.leaves ⊆ N.leaves := by
  induction S generalizing N T with
  | nil => exact (active hit).elim
  | cons p S ih =>
    obtain ⟨_,k⟩ := s.first
    intro x hx
    by_contra no
    have a : x ≠ p.1 := fun e => no (e.symm ▸ k.first)
    have t₂ : x ≠ p.2 := fun e => no (e.symm ▸ k.second)
    have m := t.keep (b := b) hx a
    have ne : (advance b T p).arcs ≠ ∅ := by
      intro ed
      obtain ⟨_,q⟩ := (advance_cases T p).resolve_left (fun e => active (e ▸ ed))
      exact t₂ ((empty_root ed m).symm.trans (empty_root ed (q.keep t q.second q.ne.symm)))
    exact no (h.sub b p (ih (h.play b p) (t.play b p) (s.tail h) hit ne m))

lemma Row.align (h : N.Phylo) (t : T.Phylo) (d : T.leaves ⊆ N.leaves)
    (s : Row b N S) (hit : (advanceAll b T S).arcs = ∅) : Aligned b N T := by
  induction S generalizing N T with
  | nil =>
    rw [advance_nil] at hit
    have m : T.root ∈ T.leaves := by rw [empty_leaves hit]; simp
    exact ⟨[],s,hit,empty_root s.2.2 (d m)⟩
  | cons p S ih =>
    by_cases q : T.arcs = ∅
    · have m : T.root ∈ T.leaves := by rw [empty_leaves q]; simp
      obtain ⟨I,i,w⟩ := s.designate h (d m)
      have eq : advanceAll b T I = tip T.root := by
        exact (congrArg (fun M : Network => advanceAll b M I) (tip_of_empty q)).trans (tip_walk _ _ _)
      exact ⟨I,i,by rw [eq];rfl,by rw [eq];exact w⟩
    obtain ⟨_,k⟩ := s.first
    have sub : (advance b T p).leaves ⊆ (advance b N p).leaves := by
      by_cases e : (advance b T p).arcs = ∅
      · obtain ⟨_,r⟩ := (advance_cases T p).resolve_left (fun z => q (z ▸ e))
        rw [empty_leaves e,empty_root e (r.keep t r.second r.ne.symm),singleton_subset_iff]
        exact k.keep h k.second k.ne.symm
      exact Row.lost (h.play b p) (t.play b p) (s.tail h) hit e
    obtain ⟨I,i,a,b⟩ := ih (h.play b p) (t.play b p) sub (s.tail h) hit
    exact ⟨p::I,i.cons h (k.changes h),a,b⟩

lemma Aligned.sub (a : Aligned b N T) (h : N.Phylo) (t : T.Phylo) :
    T.leaves ⊆ N.leaves := by
  obtain ⟨S,s,r,w⟩ := a
  by_cases z : T.arcs = ∅
  · rw [empty_leaves z,singleton_subset_iff]
    rw [tip_of_empty z,tip_walk] at w
    change (advanceAll b N S).root = T.root at w
    rw [←w]
    have m := s.2.2
    clear s w r
    induction S generalizing N with
    | nil =>
      rw [advance_nil] at m ⊢
      simp [empty_leaves m]
    | cons p S ih => exact h.sub b p (ih (h.play b p) m)
  exact s.lost h t r z

lemma Phylo.all (h : N.Phylo) :
    Cover b N ↔ ∀ T, N.TreeDisplay T → Aligned b N T := by
  rw [h.cover]
  refine forall_congr' fun T => forall_congr' fun t => ?_
  exact ⟨fun ⟨_,s,r⟩ => s.align h (h.display t.display) t.display.leaves r,
    fun ⟨_,s,r,_⟩ => ⟨_,s,r⟩⟩

lemma Aligned.cons (h : N.Phylo) (a : Slot b N p e)
    (s : Aligned b (advance b N p) (advance b T p)) : Aligned b N T := by
  obtain ⟨S,m,r,w⟩ := s
  exact ⟨p::S,m.cons h (a.changes h),r,w⟩

lemma Aligned.peek (a : Aligned b N T) (h : N.Phylo) (k : N.arcs ≠ ∅) :
    ∃ p e, Slot b N p e ∧ Aligned b (advance b N p) (advance b T p) := by
  obtain ⟨_|⟨p,S⟩,m,r,w⟩ := a
  · exact (k m.2.2).elim
  obtain ⟨_,s⟩ := m.first
  exact ⟨p,_,s,S,m.tail h,r,w⟩

lemma Phylo.row_tip (h : N.Phylo) (l : x ∈ N.leaves) :
    Aligned b N (Network.tip x) ↔ ∃ S, Row b N S := by
  constructor
  · rintro ⟨S,r,_⟩
    exact ⟨_,r⟩
  rintro ⟨_,r⟩
  obtain ⟨_,s,w⟩ := r.designate h l
  exact ⟨_,s,by rw [tip_walk];rfl,by rw [tip_walk];exact w⟩

end
end Network
end LevelOneCover
