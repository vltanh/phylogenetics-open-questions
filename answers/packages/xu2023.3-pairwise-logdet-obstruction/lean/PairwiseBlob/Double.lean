module

public import PairwiseBlob.DoubleDefs
public import PairwiseBlob.Barrier

@[expose] public section

noncomputable section

namespace PairwiseBlob.Network

open Finset

variable {V : Type} [DecidableEq V] {G : DAG V}

variable {a b c u v w x y z : V} {P Q : Finset V} {S T : V → Prop}

open Sum

variable [Fintype V]

theorem Walk.left (p : Walk G u v P) :
    Walk (double G) (inl v) (inl u) (P.image inl) := by
  induction p with
  | base => simp; exact .base _
  | @step a b P p e ih =>
    have he : (double G).edge (inl b) (inl a) := e
    have h := (Walk.single _ he).append ih
    have hm : inl a ∈ P.image (inl : V → Sum V V) := mem_image.mpr ⟨_, p.dst, rfl⟩
    rw [image_insert]
    have hset : ({inl a, inl b} : Finset (Sum V V)) ∪ P.image inl =
        insert (inl b) (P.image inl) := by
      rw [insert_union, singleton_union, insert_eq_of_mem (mem_insert_of_mem hm)]
    exact hset ▸ h

theorem Walk.right (p : Walk G u v P) :
    Walk (double G) (inr u) (inr v) (P.image inr) := by
  induction p with
  | base => simp; exact .base _
  | step _ e ih => rw [image_insert]; exact ih.step e

theorem Walk.through (p : Walk G u x P) (q : Walk G u y Q) :
    Walk (double G) (inl x) (inr y) (P.image inl ∪ Q.image inr) := by
  have he : (double G).edge (inl u) (inr u) := Eq.refl u
  have h := (p.left.step he).append q.right
  have hm : inr u ∈ Q.image (inr : V → Sum V V) := mem_image.mpr ⟨_, q.src, rfl⟩
  rw [insert_union, insert_eq_of_mem (mem_union_right _ hm)] at h
  exact h

def segment (G : DAG V) (x : V) (R : Finset (Sum V V)) : Sum V V → Prop
  | .inl y => ∃ P, Walk G y x P ∧ ∀ z ∈ P, inl z ∈ R
  | .inr y => ∃ t P Q, Walk G t x P ∧ Walk G t y Q ∧
      (∀ z ∈ P, inl z ∈ R) ∧ ∀ z ∈ Q, inr z ∈ R

theorem unpack {y : Sum V V} {R : Finset (Sum V V)}
    (p : Walk (double G) (inl x) y R) : segment G x R y := by
  induction p with
  | base =>
    exact ⟨_, .base _, fun z hz => by simp [mem_singleton.mp hz]⟩
  | @step a b _ _ e ih =>
    cases a with
    | inl u =>
      obtain ⟨P, p, hp⟩ := ih
      cases b with
      | inl v =>
        have he : G.edge v u := e
        refine ⟨_, (Walk.single _ he).append p, fun z hz => ?_⟩
        rcases mem_union.mp hz with hz | hz
        · rcases mem_insert.mp hz with rfl | hz
          · exact mem_insert_of_mem (hp _ p.src)
          · exact mem_insert.mpr (.inl (by rw [mem_singleton.mp hz]))
        exact mem_insert_of_mem (hp _ hz)
      | inr v =>
        have he : u = v := e
        subst v
        exact ⟨_, _, _, p, .base _, fun z hz => mem_insert_of_mem (hp z hz),
          fun z hz => mem_insert.mpr (.inl (by rw [mem_singleton.mp hz]))⟩
    | inr u =>
      obtain ⟨t, P, Q, p, q, hp, hq⟩ := ih
      cases b with
      | inl => exact False.elim e
      | inr v =>
        refine ⟨_, _, _, p, q.step e, fun z hz => mem_insert_of_mem (hp z hz),
          fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (hq _ hz)

theorem controls_of_barrier {α : Type} {N : Model α V} {A B : Finset α}
    (h : Barrier (double N.toDAG) (leftTaxa N A) (rightTaxa N B)) :
    (∃ v, Controls N A B v) ∨ ∃ v, Controls N B A v := by
  obtain ⟨v | v, h⟩ := h
  · left
    refine ⟨v, fun a ha b hb t P Q p q => ?_⟩
    have hm := h _ ⟨b, hb, rfl⟩ ⟨_, ⟨a, ha, rfl⟩, p.through q⟩
    simpa using hm
  · right
    refine ⟨v, fun b hb a ha t Q P q p => ?_⟩
    have hm := h _ ⟨b, hb, rfl⟩ ⟨_, ⟨a, ha, rfl⟩, p.through q⟩
    simpa using hm

end PairwiseBlob.Network
