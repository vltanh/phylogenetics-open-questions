module

public import AnchoredHybrids.Cost

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

def Gap (g : DAG V) (T : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ Descends g x y ∧ ∀ z ∈ T, Descends g x z → Descends g z y → z = x ∨ z = y

noncomputable def thin (g : DAG V) (T : Finset V) : DAG V := by
  let arcs := (T ×ˢ T).filter fun p => Gap g T p.1 p.2
  have lift {a b : V} (e : (a,b) ∈ arcs) : TransGen (Edge g) a b :=
    (reflTransGen_iff_eq_or_transGen.mp (mem_filter.mp e).2.2.1).resolve_left
      (Ne.symm (mem_filter.mp e).2.1)
  have path {a b : V} (p : TransGen (fun i j => (i,j) ∈ arcs) a b) :
      TransGen (Edge g) a b := by
    induction p with
    | single e => exact lift e
    | tail _ e ih => exact ih.trans (lift e)
  exact ⟨arcs,fun a p => g.acyclic a (path p)⟩

lemma thin_edge : Edge (thin g T) x y ↔ x ∈ T ∧ y ∈ T ∧ Gap g T x y := by
  simp [Edge,thin,and_assoc]

lemma gap_cases (e : Edge (thin g T) x y) (z' : z ∈ T)
    (a' : Descends g x z) (b' : Descends g z y) : z = x ∨ z = y :=
  (thin_edge.mp e).2.2.2.2 z z' a' b'

lemma thin_down (e : Edge (thin g T) x y) : Descends g x y :=
  (thin_edge.mp e).2.2.2.1

lemma thin_lift (p : Descends (thin g T) x y) : Descends g x y := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact down ih (thin_down e)

lemma thin_lower (hx : x ∈ T) (hy : y ∈ T) (p : Descends g x y) :
    Descends (thin g T) x y := by
  let : PartialOrder (↥T) := {
    le := fun a b => Descends g a.val b.val
    le_refl := fun _ => .refl
    le_trans := fun _ _ _ => down
    le_antisymm := fun _ _ f k => Subtype.ext (antisymm_down f k) }
  let : LocallyFiniteOrder (↥T) := LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  have step (a b : ↥T) (hh : a ⋖ b) : Edge (thin g T) a.val b.val := by
    refine thin_edge.mpr ⟨a.property,b.property,fun he => hh.lt.ne (Subtype.ext he),hh.le,?_⟩
    intro z hz az zb
    by_cases hza : z = a.val
    · exact .inl hza
    by_cases hzb : z = b.val
    · exact .inr hzb
    have lt₁ : a < (⟨z,hz⟩ : ↥T) :=
      lt_of_le_of_ne az (fun he => hza (congrArg Subtype.val he.symm))
    have lt₂ : (⟨z,hz⟩ : ↥T) < b :=
      lt_of_le_of_ne zb (fun he => hzb (congrArg Subtype.val he))
    exact (hh.2 lt₁ lt₂).elim
  have he : (⟨x,hx⟩ : ↥T) ≤ ⟨y,hy⟩ := p
  exact ReflTransGen.lift (p:=Edge (thin g T)) Subtype.val step _ _
    (le_iff_reflTransGen_covBy.mp he)

lemma thin_path (hx : x ∈ T) (hy : y ∈ T) :
    Descends (thin g T) x y ↔ Descends g x y :=
  ⟨thin_lift,thin_lower hx hy⟩

lemma thin_parent (e : Edge (thin g T) x y) :
    ∃ p, Descends g x p ∧ Edge g p y := by
  exact (ReflTransGen.cases_tail (thin_down e)).resolve_left (edge_ne e).symm

lemma thin_nest (h : T ⊆ S) : thin (thin g S) T = thin g T := by
  have he : (thin (thin g S) T).arcs = (thin g T).arcs := by
    ext ⟨a,b⟩
    change Edge _ a b ↔ Edge _ a b
    rw [thin_edge,thin_edge]
    refine and_congr_right fun ha => and_congr_right fun hb => ?_
    unfold Gap
    rw [thin_path (h ha) (h hb)]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun z => forall_congr' fun hz => ?_
    rw [thin_path (h ha) (h hz),thin_path (h hz) (h hb)]
  generalize thin (thin g S) T = a at he ⊢
  generalize thin g T = b at he ⊢
  cases a
  cases b
  congr

lemma thin_inside (e : Edge (thin g T) x y) : x ∈ T ∧ y ∈ T :=
  ⟨(thin_edge.mp e).1,(thin_edge.mp e).2.1⟩

lemma thin_nonisolated (h : Hybrid (thin g T) y) : y ∈ T := by
  obtain ⟨_,_,e,_,_⟩ := hybrid_edge_iff.mp h
  exact (thin_inside e).2

end Proof

end AnchoredHybridsDraft
