module

public import MasnHardness.Draft

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq X] [DecidableEq Y]

variable {N : Network V α} {P : Network W β} {u v w : V} {a : α} {b : β}

abbrev Edge (N : Network V α) (u v : V) := (u,v) ∈ N.arcs
abbrev Reach (N : Network V α) := Relation.ReflTransGen (Edge N)
abbrev Strict (N : Network V α) := Relation.TransGen (Edge N)
abbrev incoming (A : Finset (V × V)) (v : V) := A.filter fun e => e.2 = v
abbrev outgoing (A : Finset (V × V)) (v : V) := A.filter fun e => e.1 = v

lemma edge_src (e : Edge N u v) : u ∈ N.vertices := (N.arc_closed _ e).1

lemma edge_dst (e : Edge N u v) : v ∈ N.vertices := (N.arc_closed _ e).2

lemma lab_mem (h : N.label u = some a) : u ∈ N.vertices :=
  ((N.sink_iff u).mp ⟨a,h⟩).1

lemma edge_unmarked (e : Edge N u v) : N.label u = none := by
  cases h : N.label u with
  | none => rfl
  | some a =>
    have he := ((N.sink_iff u).mp ⟨a,h⟩).2
    have hp : 0 < (outgoing N.arcs u).card := card_pos.mpr ⟨(u,v),mem_filter.mpr ⟨e,rfl⟩⟩
    exact (he.symm.not_lt hp).elim

lemma edge_not_root (e : Edge N u v) : v ≠ N.root := by
  rintro rfl
  exact N.root_indegree.symm.not_lt
    (card_pos.mpr ⟨(u,N.root),mem_filter.mpr ⟨e,rfl⟩⟩)

lemma edge_ne (e : Edge N u v) : u ≠ v := by
  rintro rfl
  exact N.acyclic _ (.single e)

lemma labels_iff [DecidableEq α] : a ∈ Labels N ↔ ∃ v, N.label v = some a := by
  unfold Labels
  rw [mem_biUnion]
  constructor
  · rintro ⟨x,_,h⟩
    refine ⟨x,?_⟩
    cases ht : N.label x <;> simp [ht] at h
    exact congrArg some h.symm
  · rintro ⟨x,h⟩
    exact ⟨x,lab_mem h,by simp [h]⟩

lemma label_in [DecidableEq α] (h : N.label u = some a) : a ∈ Labels N := labels_iff.mpr ⟨u,h⟩

lemma edge_reach (e : Edge N u v) : Reach N u v := .single e

lemma edge_reach_strict (e : Edge N u v) (h : Reach N v w) : Strict N u w := by
  induction h with
  | refl => exact .single e
  | tail _ e ih => exact ih.tail e

lemma reach_edge_strict (h : Reach N u v) (e : Edge N v w) : Strict N u w := by
  induction h generalizing w with
  | refl => exact .single e
  | tail _ hv ih => exact (ih hv).tail e

lemma reach_antisymm (h : Reach N u v) (g : Reach N v u) : u = v := by
  rcases h.cases_head with e | ⟨c,e,t⟩
  · exact e
  · exact (N.acyclic u (edge_reach_strict e (t.trans g))).elim

lemma reach_to_mem (h : Reach N u v) (hu : u ∈ N.vertices) : v ∈ N.vertices := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨_,_,e⟩
  · exact hu
  · exact edge_dst e

lemma reach_of_sink (ha : N.label u = some a) (h : Reach N u v) : u = v := by
  rcases h.cases_head with e | ⟨c,e,_⟩
  · exact e
  · rw [edge_unmarked e] at ha
    contradiction

lemma labels_size [DecidableEq α] (N : Network V α) : (Labels N).card ≤ N.vertices.card := by
  let f := fun x => N.label x
  have h : (Labels N).image some ⊆ N.vertices.image f := by
    intro t ht
    obtain ⟨a,h,rfl⟩ := mem_image.mp ht
    obtain ⟨x,h⟩ := labels_iff.mp h
    exact mem_image.mpr ⟨x,lab_mem h,h⟩
  have g := (card_le_card h).trans card_image_le
  rwa [card_image_of_injective _ (show Function.Injective (some : α → Option α) from
    fun _ _ h => Option.some.inj h)] at g

end
end MasnHardnessChallenge
