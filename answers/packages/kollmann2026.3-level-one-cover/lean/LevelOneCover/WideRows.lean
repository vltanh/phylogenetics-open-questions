module

public import LevelOneCover.Slot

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

@[simp] lemma advance_nil : advanceAll b N [] = N := rfl

@[simp] lemma advance_cons : advanceAll b N (p :: S) = advanceAll b (advance b N p) S := rfl

lemma Phylo.sub (h : N.Phylo) (b : Bool) (p : Pair) :
    (advance b N p).leaves ⊆ N.leaves := (h.advance_display b p).leaves

lemma Phylo.length_bound (h : N.Phylo) (s : effective b N S) :
    S.length + (advanceAll b N S).arcs.card ≤ N.arcs.card := by
  induction S generalizing N with
  | nil => simp
  | cons p S ih =>
    rw [effective] at s
    rw [List.length_cons,advance_cons]
    have := ih (h.play b p) s.2
    obtain ⟨_,t⟩ := (advance_cases N p).resolve_left s.1
    have := t.lt h
    omega

lemma Phylo.finish (h : N.Phylo) (he : (advanceAll b N S).arcs = ∅)
    (hx : x ∈ N.leaves) : (advanceAll b N S).root = x ∨ ∃ q ∈ S, q.1 = x := by
  induction S generalizing N with
  | nil => exact .inl (empty_root he hx)
  | cons p S ih =>
    by_cases e : p.1 = x
    · exact .inr ⟨p,List.mem_cons_self,e⟩
    rw [advance_cons]
    rcases ih (h.play b p) he (h.keep hx (Ne.symm e)) with eq|⟨q,hq,e⟩
    · exact .inl eq
    exact .inr ⟨q,List.mem_cons_of_mem _ hq,e⟩

lemma Phylo.last (h : N.Phylo) (eff : effective b N (p :: S))
    (he : (advanceAll b N (p :: S)).arcs = ∅) :
    ((p :: S).getLast?.map Prod.snd) = some (advanceAll b N (p :: S)).root := by
  induction S generalizing N p with
  | nil =>
    rw [effective] at eff
    obtain ⟨_,hp⟩ := (advance_cases N p).resolve_left eff.1
    have h₁ := empty_root he (hp.keep h hp.second hp.ne.symm)
    exact congrArg some h₁.symm
  | cons q S ih =>
    rw [effective] at eff
    exact ih (h.play b p) eff.2 he

lemma Phylo.row (h : N.Phylo) (eff : effective b N S) (he : (advanceAll b N S).arcs = ∅) :
    Row b N S := by
  refine ⟨?_,eff,he⟩
  induction S generalizing N with
  | nil => simp [CPS,sequenceCondition]
  | cons p S ih =>
    rw [effective] at eff
    obtain ⟨_,hp⟩ := (advance_cases N p).resolve_left eff.1
    obtain ⟨hs,hc⟩ := ih (h.play b p) eff.2 he
    constructor
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq'
      · exact ⟨hp.ne,hp.first,hp.second⟩
      obtain ⟨ne,fx,fy⟩ := hs q hq'
      exact ⟨ne,h.sub b p fx,h.sub b p fy⟩
    rw [sequenceCondition]
    refine ⟨?_,hc⟩
    rcases (Phylo.finish (S := S) (h.play b p) he (hp.keep h hp.second hp.ne.symm))
      with hw|hh
    · left
      cases S with
      | nil => rfl
      | cons q S => rw [Phylo.last (h.play b p) eff.2 he,hw]; rfl
    exact .inr hh


lemma Row.tail (s : Row b N (p::S)) (h : N.Phylo) : Row b (advance b N p) S := by
  have a := s.2.1
  rw [effective] at a
  exact (h.play b p).row a.2 s.2.2

lemma Row.first (s : Row b N (p::S)) : ∃ e, Slot b N p e := by
  have a := s.2.1
  rw [effective] at a
  exact (advance_cases N p).resolve_left a.1

lemma Row.cons (s : Row b (advance b N p) S) (h : N.Phylo) (z : advance b N p ≠ N) :
    Row b N (p::S) :=
  h.row (by rw [effective];exact ⟨z,s.2.1⟩) s.2.2

lemma Phylo.cover (h : N.Phylo) :
    Cover b N ↔ ∀ T, N.TreeDisplay T → Joint b N T := by
  constructor
  · rintro ⟨F,u,d⟩ T t
    obtain ⟨S,s,q⟩ := d T t
    exact ⟨S,u S s,q⟩
  intro f
  refine ⟨(words N.leaves N.arcs.card).filter (Row b N),fun _ s => (mem_filter.mp s).2,?_⟩
  intro T t
  obtain ⟨S,m,q⟩ := f T t
  refine ⟨S,mem_filter.mpr ⟨words_iff.mpr ⟨?_,fun p l => (m.1.1 p l).2⟩,m⟩,q⟩
  have := h.length_bound m.2.1
  omega

end
end Network
end LevelOneCover
