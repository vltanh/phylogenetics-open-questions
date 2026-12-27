module

public import OutgroupRestriction.Defs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestrictionProof
open OutgroupRestriction Finset

/-- `thm:commute`. Every direction in an undirected
    component is fixed once the root of its tree is fixed. -/
theorem rooted_orientation_unique {V : Type*} (adjacent : V → V → Prop)
    (depth : V → ℕ) (first second : V → V → Prop)
    (hfirst : ∀ u v, first u v ↔ adjacent u v ∧ depth u + 1 = depth v)
    (hsecond : ∀ u v, second u v ↔ adjacent u v ∧ depth u + 1 = depth v) :
    first = second := by
  funext u v
  exact propext ((hfirst u v).trans (hsecond u v).symm)

/-- `prop:loss`. The observed rooted restrictions differ in reticulation count. -/
theorem rooted_witness_counts :
    (reticulations withTwoReticulations).card = 2 ∧
    (reticulations afterCollapse).card = 0 := by
  decide

/-- `prop:loss`. Suppressing the two-attachment blob gives the rooted tree
    underlying the same outgroup-anchored quartet. -/
theorem witness_two_attachment_collapse :
    collapseTwoAttachment retainedBlob 0 10 withTwoReticulations = afterCollapse := by
  decide

/-- `thm:local`. Padding the union of a crucial set with the proposed
    outgroup and raising its size to three stays within the arity bound. -/
theorem padded_witness_bound {L : Type*} [DecidableEq L]
    (taxa crucial : Finset L) (outgroup : L) (level : ℕ)
    (hq : 3 ≤ taxa.card) (hlevel : crucial.card ≤ level)
    (hsub : crucial ⊆ taxa) (hout : outgroup ∈ taxa) :
    max 3 (insert outgroup crucial).card ≤ queryArity taxa.card level := by
  have hbound := card_le_card (insert_subset hout hsub)
  have hcard := card_insert_le outgroup crucial
  unfold queryArity
  omega

/-- `thm:local`. Given hereditary eligibility and a small witness for each
    ineligible leaf, checking all padded restrictions of that size is exact. -/
theorem eligible_iff_padded_checks {L : Type*} [DecidableEq L] (taxa : Finset L)
    (o : L) (q : ℕ) (eligible : Finset L → Prop) (hq : q ≤ taxa.card)
    (hereditary : ∀ small large : Finset L, o ∈ small → small ⊆ large →
      large ⊆ taxa → eligible large → eligible small)
    (witness : ¬ eligible taxa → ∃ small ⊆ taxa,
      o ∈ small ∧ small.card ≤ q ∧ ¬ eligible small) :
    eligible taxa ↔ ∀ sample ⊆ taxa, o ∈ sample → sample.card = q → eligible sample := by
  constructor
  · exact fun h S hS ho _ => hereditary S taxa ho hS (Subset.refl _) h
  intro h
  by_contra hn
  obtain ⟨W,hW,ho,hw,bad⟩ := witness hn
  obtain ⟨S,ws,st,sc⟩ := exists_subsuperset_card_eq hW hw hq
  exact bad (hereditary W S ho ws st (h S st (ws ho) sc))

/-- `thm:commute`. On the marked image, reattaching the leaf gives an explicit
inverse to the rooted projection, so projected equality reflects equality. -/
theorem marked_inverse {M V : Type*} (attach : V → M) (root : M → V)
    (eligible : M → Prop) (inverse : ∀ N, eligible N → attach (root N) = N)
    (N P : M) (hn : eligible N) (hp : eligible P) :
    root N = root P ↔ N = P := by
  constructor
  · intro eq
    exact (inverse N hn).symm.trans ((congrArg attach eq).trans (inverse P hp))
  exact congrArg root

end OutgroupRestrictionProof
