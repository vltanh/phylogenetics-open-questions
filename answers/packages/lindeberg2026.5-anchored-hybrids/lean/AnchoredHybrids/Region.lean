module

public import AnchoredHybrids.Median
public import AnchoredHybrids.Frame

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

lemma avoid_end (ha : a ≠ u) (hb : b ≠ u) (p : Avoid2 g a b u x) :
    x ≠ a ∧ x ≠ b := by
  rcases ReflTransGen.cases_tail p with h | ⟨_,_,e⟩
  · exact h ▸ And.intro ha.symm hb.symm
  exact e.2.1

lemma avoid_swap (p : Avoid2 g b a u x) : Avoid2 g a b u x :=
  Walk.relax p (fun _ h => h.symm)

lemma path_meets (p : Descends g x y) (h : ¬ Avoid2 g a b x y) :
    (Descends g x a ∧ Descends g a y) ∨ (Descends g x b ∧ Descends g b y) := by
  by_contra hn
  apply h
  refine directed_walk p ?_
  intro z l r
  constructor
  · rintro rfl
    exact hn (.inl ⟨l,r⟩)
  rintro rfl
  exact hn (.inr ⟨l,r⟩)

structure Region (g : DAG V) (W S : Finset V) (u a b : V) : Prop where
  inside : u ∈ S
  left : a ≠ u
  right : b ≠ u
  out : ∀ v ∈ W, ¬ Avoid2 g a b u v
  au : Descends g a u
  ub : Descends g u b

variable [Fintype V]

lemma orient (h : Frame g W S) (hu : u ∈ S)
    (ha : a ≠ u) (hb : b ≠ u) (cut : ∀ v ∈ W, ¬ Avoid2 g a b u v) :
    Region g W S u a b ∨ Region g W S u b a := by
  obtain ⟨x,hx,y,hy,p,q⟩ := h.between u hu
  have hl := path_meets p (a:=a) (b:=b) (fun t => cut _ hx (Walk.flip t))
  have hr := path_meets q (cut _ hy)
  rcases hl with ⟨_,xa⟩ | ⟨_,xb⟩ <;> rcases hr with ⟨ay,_⟩ | ⟨by',_⟩
  · exact (ha (antisymm_down xa ay)).elim
  · exact .inl ⟨hu,ha,hb,cut,xa,by'⟩
  · exact .inr ⟨hu,hb,ha,fun v hv t => cut v hv (avoid_swap t),xb,ay⟩
  exact (hb (antisymm_down xb by')).elim

namespace Region

variable (r : Region g W S u a b) (fr : Frame g W S)
include r

omit [Fintype V] in
lemma not_rev : ¬ Descends g b a := by
  intro rev
  exact r.left (antisymm_down r.au (down r.ub rev))

include fr in
lemma bounds (hv : v ∈ S) (p : Avoid2 g a b u v) : Descends g a v ∧ Descends g v b := by
  obtain ⟨x,hx,y,hy,e,f⟩ := fr.between v hv
  have hl := path_meets e (a:=a) (b:=b) (fun t => r.out _ hx (Walk.join p (Walk.flip t)))
  have hr := path_meets f (a:=a) (b:=b) (fun t => r.out _ hy (Walk.join p t))
  obtain ⟨va,vb⟩ := avoid_end r.left r.right p
  rcases hl with ⟨_,xa⟩ | ⟨_,xb⟩ <;> rcases hr with ⟨ay,_⟩ | ⟨by',_⟩
  · exact (va (antisymm_down ay xa)).elim
  · exact ⟨xa,by'⟩
  · exact (r.not_rev (down xb ay)).elim
  exact (vb (antisymm_down by' xb)).elim

end Region

end Proof

end AnchoredHybridsDraft
