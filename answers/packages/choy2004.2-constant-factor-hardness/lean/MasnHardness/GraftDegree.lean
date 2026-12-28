module

public import MasnHardness.GraftData

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {V W X Y α β : Type} [DecidableEq V] [DecidableEq W]
  [DecidableEq X] [DecidableEq Y]

variable {N : Network V α} {P : Network W β} {u v w : V} {a : α} {b : β}

open GraftVertex

lemma incoming_map (f : V → W) (hf : Function.Injective f)
    (A : Finset (V × V)) (B : Finset (W × W)) (v : V)
    (he : ∀ x, (x,f v) ∈ B ↔ ∃ u, (u,v) ∈ A ∧ f u = x) :
    (incoming B (f v)).card = (incoming A v).card := by
  have h : incoming B (f v) = (incoming A v).image (Prod.map f f) := by
    ext ⟨x,y⟩
    simp only [incoming,mem_filter,mem_image]
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨u,g,h⟩ := (he _).mp e
      exact ⟨(u,v),⟨g,rfl⟩,Prod.ext h rfl⟩
    · rintro ⟨⟨u,w⟩,⟨g,t⟩,e⟩
      change w = v at t
      subst w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(he _).mpr ⟨u,g,rfl⟩,rfl⟩
  rw [h,card_image_of_injective _ (hf.prodMap hf)]

lemma outgoing_map (f : V → W) (hf : Function.Injective f)
    (A : Finset (V × V)) (B : Finset (W × W)) (v : V)
    (he : ∀ x, (f v,x) ∈ B ↔ ∃ u, (v,u) ∈ A ∧ f u = x) :
    (outgoing B (f v)).card = (outgoing A v).card := by
  have h : outgoing B (f v) = (outgoing A v).image (Prod.map f f) := by
    ext ⟨x,y⟩
    simp only [outgoing,mem_filter,mem_image]
    constructor
    · rintro ⟨e,rfl⟩
      obtain ⟨u,g,h⟩ := (he _).mp e
      exact ⟨(v,u),⟨g,rfl⟩,Prod.ext rfl h⟩
    · rintro ⟨⟨w,u⟩,⟨g,t⟩,e⟩
      change w = v at t
      subst w
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(he _).mpr ⟨u,g,rfl⟩,rfl⟩
  rw [h,card_image_of_injective _ (hf.prodMap hf)]

variable [DecidableEq α]

lemma g_outer_in (N : Network V α) (P : Network W β) (v : V) :
    (incoming (gArcs N P) (mount N P v)).card = (incoming N.arcs v).card := by
  apply incoming_map _ (mount_ne _ _)
  intro x
  constructor
  · intro h
    rcases g_arc h with ⟨i,j,e,rfl,g⟩|⟨a,_,i,j,e,rfl,g⟩
    · have y := mount_ne N P g
      subst j
      exact ⟨i,e,mount_edge _ e⟩
    · unfold mount at g
      cases c : N.label v <;> simp only [c] at g
      · contradiction
      · exact (edge_not_root e (inner.inj g).2.symm).elim
  · rintro ⟨u,e,rfl⟩
    exact g_mount_arc _ e

lemma g_outer_out (P : Network W β) (h : N.label v = none) :
    (outgoing (gArcs N P) (outer v)).card = (outgoing N.arcs v).card := by
  rw [show outer v = mount N P v from by simp [mount,h]]
  apply outgoing_map _ (mount_ne _ _)
  intro x
  constructor
  · intro t
    rcases g_arc t with ⟨i,j,e,g,rfl⟩|⟨a,_,i,j,e,g,rfl⟩
    · rw [← mount_edge P e] at g
      have y := mount_ne N P g
      subst i
      exact ⟨j,e,rfl⟩
    · simp [mount,h] at g
  · rintro ⟨u,e,rfl⟩
    exact g_mount_arc _ e

lemma g_inner_in (ha : a ∈ Labels N) {x : W} (hx : x ≠ P.root) :
    (incoming (gArcs N P) (inner a x)).card = (incoming P.arcs x).card := by
  apply incoming_map _ (inner_inj _ _)
  intro y
  constructor
  · intro h
    rcases g_arc h with ⟨i,j,e,rfl,g⟩|⟨a',_,i,j,e,rfl,g⟩
    · unfold mount at g
      cases c : N.label j <;> simp only [c] at g
      · contradiction
      · exact (hx (inner.inj g).2).elim
    · obtain ⟨rfl,rfl⟩ := inner.inj g
      exact ⟨i,e,rfl⟩
  · rintro ⟨u,e,rfl⟩
    exact g_inner_arc ha e

lemma g_inner_out (P : Network W β) (ha : a ∈ Labels N) (x : W) :
    (outgoing (gArcs N P) (inner a x)).card = (outgoing P.arcs x).card := by
  apply outgoing_map _ (inner_inj _ _)
  intro y
  constructor
  · intro h
    rcases g_arc h with ⟨i,j,e,g,rfl⟩|⟨a',_,i,j,e,g,rfl⟩
    · contradiction
    · obtain ⟨rfl,rfl⟩ := inner.inj g
      exact ⟨j,e,rfl⟩
  · rintro ⟨u,e,rfl⟩
    exact g_inner_arc ha e

end
end MasnHardnessChallenge
