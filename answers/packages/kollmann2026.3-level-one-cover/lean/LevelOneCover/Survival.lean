module

public import LevelOneCover.TreesCommon

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma interchange (h : N.Binary) (a : x ∈ N.leaves) (b : y ∈ N.leaves)
    (f : N.E u x) (g : N.E u y) : N.ren (Equiv.swap x y) = N := by
  refine ren_ext _ (Equiv.swap_apply_of_ne_of_ne (f.nonroot h.clean).symm
    (g.nonroot h.clean).symm) ?_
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
  have same := (parents_unique.mp (f.leaf_column h a) v).trans
    (parents_unique.mp (g.leaf_column h b) v).symm
  by_cases m : w = x
  · subst w;rw [Equiv.swap_apply_left];exact same.symm
  by_cases n : w = y
  · subst w;rw [Equiv.swap_apply_right];exact same
  rw [Equiv.swap_apply_of_ne_of_ne m n]

lemma designate (h : N.Binary) (s : MinimalReduction N S) (l : x ∈ N.leaves) :
    ∃ I, MinimalReduction N I ∧ wins N I = x := by
  induction S generalizing N x with
  | nil => exact ⟨[],s,empty_root s.2.2 l⟩
  | cons p S ih =>
    obtain ⟨e,k⟩ := s.first
    have next := s.tail h
    by_cases d : x ∈ (N.pick p).leaves
    · obtain ⟨I,i,w⟩ := ih (h.pick p) next d
      exact ⟨p::I,i.cons h k.changes,w⟩
    have eq : x = p.1 := by_contra fun n => d (k.keep h l n)
    subst x
    obtain ⟨u,v,f,g,c⟩ := k.bases
    rcases c with ⟨rfl,rfl⟩|⟨_,r,_,rfl⟩
    · have swap := interchange h k.first k.second ((parents_unique.mp f _).mpr rfl)
        ((parents_unique.mp g _).mpr rfl)
      obtain ⟨I,i,w⟩ := ih (h.pick p) next (k.keep h k.second k.ne.symm)
      have row := (i.cons h k.changes).rename h (Equiv.swap p.1 p.2)
      have eq := h.ren_reduce (Equiv.swap p.1 p.2) (p::I)
      rw [swap] at row eq
      refine ⟨_,row,?_⟩
      change ((N.pick p).reduce I).root = p.2 at w
      rw [wins,eq,ren_root,reduce_cons,w,Equiv.swap_apply_right]
    exfalso
    apply d
    rw [(k.moves h).1.leaves]
    exact trim_leaf_keep k.first fun e => ((parents_unique.mp f _).mpr rfl).not_leaf (e.symm ▸ k.first)

lemma lost_label (h : N.Binary) (t : T.Binary) (s : MinimalReduction N S)
    (hit : (T.reduce S).arcs = ∅) (active : T.arcs ≠ ∅) :
    T.leaves ⊆ N.leaves := by
  induction S generalizing N T with
  | nil => exact (active hit).elim
  | cons p S ih =>
    obtain ⟨_,k⟩ := s.first
    intro x hx
    by_contra no
    have a : x ≠ p.1 := fun e => no (e.symm ▸ k.first)
    have b : x ≠ p.2 := fun e => no (e.symm ▸ k.second)
    have m := t.pick_keep hx a
    have ne : (T.pick p).arcs ≠ ∅ := by
      intro ed
      obtain ⟨_,q⟩ := (T.pick_cases p).resolve_left (fun e => active (e ▸ ed))
      exact b ((empty_root ed m).symm.trans (empty_root ed (q.keep t q.second q.ne.symm)))
    exact no (h.pick_subset p (ih (h.pick p) (t.pick p) (s.tail h) hit ne m))

lemma survive_finish (h : N.Binary) (t : T.Binary) (d : T.leaves ⊆ N.leaves)
    (s : MinimalReduction N S) (hit : (T.reduce S).arcs = ∅) : CommonSurvives N T := by
  induction S generalizing N T with
  | nil =>
    rw [reduce_nil] at hit
    have m : T.root ∈ T.leaves := by rw [empty_leaves hit]; simp
    exact ⟨[],s,hit,empty_root s.2.2 (d m)⟩
  | cons p S ih =>
    by_cases q : T.arcs = ∅
    · have m : T.root ∈ T.leaves := by rw [empty_leaves q]; simp
      obtain ⟨I,i,w⟩ := designate h s (d m)
      have eq : T.reduce I = tip T.root := by
        exact (congrArg (fun M : Network => M.reduce I) (tip_of_empty q)).trans (reduce_tip _ _)
      exact ⟨I,i,by rw [eq];rfl,by rw [eq];exact w⟩
    obtain ⟨_,k⟩ := s.first
    have sub : (T.pick p).leaves ⊆ (N.pick p).leaves := by
      by_cases e : (T.pick p).arcs = ∅
      · obtain ⟨_,r⟩ := (T.pick_cases p).resolve_left (fun z => q (z ▸ e))
        rw [empty_leaves e,empty_root e (r.keep t r.second r.ne.symm),singleton_subset_iff]
        exact k.keep h k.second k.ne.symm
      exact lost_label (h.pick p) (t.pick p) (s.tail h) hit e
    obtain ⟨I,i,a,b⟩ := ih (h.pick p) (t.pick p) sub (s.tail h) hit
    exact ⟨p::I,i.cons h k.changes,a,b⟩

lemma survives_iff (h : N.Binary) (t : T.Binary) (d : T.leaves ⊆ N.leaves) :
    CommonMinimal N T ↔ CommonSurvives N T := by
  constructor
  · rintro ⟨S,⟨c,e,p⟩,m⟩
    exact survive_finish h t d ⟨c,m,e⟩ p
  rintro ⟨S,⟨c,m,e⟩,p,_⟩
  exact ⟨S,⟨c,e,p⟩,m⟩

lemma finite_iff :
    FiniteCover N ↔ ∀ T, N.Displays T → CommonMinimal N T := by
  constructor
  · rintro ⟨F,L,H⟩ T d
    obtain ⟨S,m,e⟩ := H _ d
    obtain ⟨c,t,s⟩ := L _ m
    exact ⟨S,⟨c,s,e⟩,t⟩
  intro f
  refine ⟨N.candidates false,fun _ m => (mem_candidates.mp m).1,?_⟩
  intro T d
  obtain ⟨S,⟨c,e,p⟩,a⟩ := f _ d
  exact ⟨S,mem_candidates.mpr ⟨⟨c,a,e⟩,by simp⟩,p⟩

def UniversalSurvival (N : Network) :=
  ∀ T, N.TreeDisplay T → CommonSurvives N T

lemma universal_iff (b : N.Binary) :
    FiniteCover N ↔ UniversalSurvival N := by
  rw [finite_iff]
  constructor
  · intro f T d
    exact (survives_iff b (d.tree b).1 d.display.leaves).mp (f _ (d.displays b))
  intro f T d
  obtain ⟨U,m,q,e⟩ := d.representative b
  exact (survives_iff b d.1.1 d.2.1).mpr (q.transfer e (f _ m))

end
end LevelOneCover
