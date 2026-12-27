module

public import BlobIsomorphism.Partner

set_option autoImplicit false

@[expose] public section

namespace BlobIsomorphismProof

open BlobIsomorphism

/-- The common index contains only positions occupied by an input vertex. -/
theorem positions_finite {V W : Type} [Finite V] [Finite W] (G : Network V) (H : Network W)
    (a : V) (b : W) : Finite (Positions G H a b) ∧
      Nat.card (Positions G H a b) ≤ Nat.card V + Nat.card W := by
  let : Fintype V := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  let f : V ⊕ W → Positions G H a b :=
    fun u => ⟨Sum.elim (place G a) (place H b) u, u, rfl⟩
  have hs : Function.Surjective f := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact ⟨Finite.of_surjective f hs, (Nat.card_le_card_of_surjective _ hs).trans_eq Nat.card_sum⟩

/-- A direct comparison of networks given by their binary rooted partners. -/
theorem input_decision {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    (hg : Input G a) (hh : Input H b) :
    Nonempty (Iso G H) ↔ ∀ i, Nonempty (BlobMatch G H a b i) := by
  exact network_reduction (partner_laws hg).toProper (partner_laws hh).toProper

/-- The product of simple-graph counts is exact even for asymmetric pairs. -/
theorem input_count {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Input G a) (hh : Input H b) :
    Nat.card (Iso G H) = ∏ i, Nat.card (BlobMatch G H a b i) := by
  exact network_count (partner_laws hg).toProper (partner_laws hh).toProper

private lemma isolated {V C : Type} [Subsingleton V] (G : Table V C) :
    Nat.card (Iso G G) = 1 := by
  have : Subsingleton (Iso G G) :=
    ⟨fun _ _ => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _)⟩
  have : Nonempty (Iso G G) := ⟨(idStab G ∅).val⟩
  exact Nat.card_unique

/-- The total nonzero count is a power of two controlled by the individual blob ranks. -/
theorem count_exponent {V W : Type} [Finite V] [Finite W]
    {G : Network V} {H : Network W} {a : V} {b : W}
    [Fintype (Positions G H a b)] (hg : Input G a) (hh : Input H b)
    (r : Positions G H a b → ℕ)
    (hr : ∀ i, Nontrivial (Part G a i.val) → HasRank (blob G a i.val) (r i)) :
    Nat.card (Iso G H) = 0 ∨
      ∃ d : ℕ, d ≤ ∑ i, (r i - 1) ∧ Nat.card (Iso G H) = 2 ^ d := by
  by_cases h : Nonempty (Iso G H)
  · right
    have bg := partner_laws hg
    have bh := partner_laws hh
    have he := (graph_correspondence bg.toProper bh.toProper).mp h
    have hc (i : Positions G H a b) :
        ∃ d : ℕ, d ≤ r i - 1 ∧ Nat.card (Matches G H a b i) = 2 ^ d := by
      obtain ⟨e⟩ := he i
      rw [fibre_count e]
      rcases subsingleton_or_nontrivial (Part G a i.val) with hs | hs
      · exact ⟨0, Nat.zero_le _, isolated _⟩
      · exact blob_symmetry bg (hr i hs)
    choose d hd hcount using hc
    refine ⟨∑ i, d i, Finset.sum_le_sum (fun i _ => hd i), ?_⟩
    rw [graph_count bg.toProper bh.toProper, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _ => hcount i)
  · left
    have := not_nonempty_iff.mp h
    simp

end BlobIsomorphismProof
