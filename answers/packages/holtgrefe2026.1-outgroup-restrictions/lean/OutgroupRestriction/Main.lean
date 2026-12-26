import OutgroupRestriction.Defs

namespace OutgroupRestriction

/-- Theorem 1, inverse criterion. Every direction in an undirected
    component is fixed once the root of its tree is fixed. -/
theorem rooted_orientation_unique {V : Type*} (adjacent : V → V → Prop)
    (depth : V → ℕ) (first second : V → V → Prop)
    (hfirst : ∀ u v, first u v ↔ adjacent u v ∧ depth u + 1 = depth v)
    (hsecond : ∀ u v, second u v ↔ adjacent u v ∧ depth u + 1 = depth v) :
    first = second := by
  sorry

/-- Section 3. The two observed rooted restrictions differ in reticulation count. -/
theorem rooted_witness_counts :
    (reticulations withTwoReticulations).card = 2 ∧
    (reticulations afterCollapse).card = 0 := by
  sorry

/-- Section 3. Suppressing the two-attachment blob gives the rooted tree
    underlying the same outgroup-anchored quartet. -/
theorem witness_two_attachment_collapse :
    collapseTwoAttachment retainedBlob 0 10 withTwoReticulations = afterCollapse := by
  sorry

/-- Theorem 3. Padding the union of a crucial set with the proposed
    outgroup and raising its size to three stays within the arity bound. -/
theorem padded_witness_bound {L : Type*} [DecidableEq L]
    (taxa crucial : Finset L) (outgroup : L) (level : ℕ)
    (hq : 3 ≤ taxa.card) (hlevel : crucial.card ≤ level)
    (hsub : crucial ⊆ taxa) (hout : outgroup ∈ taxa) :
    max 3 (insert outgroup crucial).card ≤ queryArity taxa.card level := by
  sorry

/-- Theorem 3. Given hereditary eligibility and a small witness for each
    ineligible leaf, checking all padded restrictions of that size is exact. -/
theorem eligible_iff_padded_checks {L : Type*} [DecidableEq L] (taxa : Finset L)
    (o : L) (q : ℕ) (eligible : Finset L → Prop) (hq : q ≤ taxa.card)
    (hereditary : ∀ small large : Finset L, o ∈ small → small ⊆ large →
      large ⊆ taxa → eligible large → eligible small)
    (witness : ¬ eligible taxa → ∃ small ⊆ taxa,
      o ∈ small ∧ small.card ≤ q ∧ ¬ eligible small) :
    eligible taxa ↔ ∀ sample ⊆ taxa, o ∈ sample → sample.card = q → eligible sample := by
  sorry

end OutgroupRestriction
