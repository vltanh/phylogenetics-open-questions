module

public import BlobIsomorphism.Encode
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

variable {V C : Type} {G : Table V C}

private def dartEquiv (G : Table V C) : Dart G ≃ Σ x, Neighbour G x where
  toFun d := ⟨d.val.1, d.val.2, d.property⟩
  invFun d := ⟨(d.fst, d.snd.val), d.snd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The support construction uses at most one original and three dart vertices per row. -/
theorem encoded_size {V C : Type} [Finite V] {G : Table V C} (h : Trivalent G) :
    Nat.card (Node G) ≤ 4 * Nat.card V := by
  let : Fintype V := Fintype.ofFinite _
  have hc : (∑ x : V, Nat.card (Neighbour G x)) ≤ ∑ _x : V, 3 :=
    Finset.sum_le_sum (fun x _ => h x)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at hc
  change _ ≤ Nat.card V * 3 at hc
  rw [Nat.card_sum, Nat.card_congr (dartEquiv G), Nat.card_sigma]
  omega

/-- The expansion is an undirected simple graph. -/
theorem encoded_simple {V C : Type} (G : Table V C) :
    (∀ u v, touch G u v → touch G v u) ∧ ∀ u, ¬ touch G u u := by
  constructor
  · rintro (u | d) (v | t) h
    · contradiction
    · exact Eq.symm h
    · exact Eq.symm h
    · exact ⟨h.2.symm, h.1.symm⟩
  · rintro (u | d) h
    · contradiction
    · exact d.property.1 h.1

private lemma source_degree [Finite V] (h : Trivalent G) (x : V) :
    Nat.card {v : Node G // touch G (.inl x) v} ≤ 3 := by
  have ev : ∀ v : {v : Node G // touch G (.inl x) v}, ∃ y : Neighbour G x,
      ∃ d : Dart G, v.val = .inr d ∧ d.val = (x, y.val) := by
    rintro ⟨v | d, hv⟩
    · contradiction
    · change x = d.val.1 at hv
      subst x
      exact ⟨⟨d.val.2, d.property⟩, d, rfl, rfl⟩
  choose f hf using ev
  apply le_trans _ (h x)
  apply Nat.card_le_card_of_injective f
  intro u v he
  obtain ⟨s, hs, hu⟩ := hf u
  obtain ⟨t, ht, hv⟩ := hf v
  apply Subtype.ext
  rw [hs, ht]
  exact congrArg Sum.inr (Subtype.ext (by rw [hu, hv, he]))

private lemma dart_degree (G : Table V C) (d : Dart G) :
    Nat.card {v : Node G // touch G (.inr d) v} ≤ 2 := by
  let f : {v : Node G // touch G (.inr d) v} → Bool := fun n => n.val.isLeft
  have hinj : Function.Injective f := by
    rintro ⟨u | s, hu⟩ ⟨v | t, hv⟩ he
    · exact Subtype.ext (congrArg Sum.inl (hu.symm.trans hv))
    · contradiction
    · contradiction
    · exact Subtype.ext (congrArg Sum.inr (Subtype.ext (Prod.ext
        (hu.2.symm.trans hv.2) (hu.1.symm.trans hv.1))))
  simpa using Nat.card_le_card_of_injective f hinj

/-- The degree bound survives conversion to a simple graph. -/
theorem encoded_degree {V C : Type} [Finite V] {G : Table V C} (h : Trivalent G)
    (u : Node G) : Nat.card {v : Node G // touch G u v} ≤ 3 := by
  cases u with
  | inl x => exact source_degree h x
  | inr d => exact le_trans (dart_degree G d) (by decide)

lemma induced_degree [Finite V] {U D : Type} {H : Table U D} (f : U → V)
    (hf : Function.Injective f) (he : ∀ u v, H.edge u v = G.edge (f u) (f v))
    (x : U) : Nat.card (Neighbour H x) ≤ Nat.card (Neighbour G (f x)) := by
  let g : Neighbour H x → Neighbour G (f x) := fun y =>
    ⟨f y.val, hf.ne y.property.1, by rw [Adj, ← he, ← he]; exact y.property.2⟩
  exact Nat.card_le_card_of_injective g (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

/-- Deleting fixed vertices cannot increase a row's support. -/
theorem core_trivalent {V C : Type} [Finite V] {G : Table V C}
    (h : Trivalent G) (p : C → Prop) : Trivalent (core G p) := by
  intro x
  exact le_trans (induced_degree Subtype.val Subtype.val_injective (fun _ _ => rfl) x) (h _)

end BlobIsomorphismProof
