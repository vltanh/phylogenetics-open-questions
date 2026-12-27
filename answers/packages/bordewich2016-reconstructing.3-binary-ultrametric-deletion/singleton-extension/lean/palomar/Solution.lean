import SingletonObstructions

namespace SingletonObstructionsChallenge
open SingletonObstructions

variable {Taxon : Type*} [Fintype Taxon] [DecidableEq Taxon]

theorem valid_remainder_iff_hits (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    ValidOn d (Finset.univ \ K) ↔ Hits d K := by
  exact SingletonObstructions.valid_remainder_iff_hits d K

theorem hits_iff_no_forbidden_subset (d : Taxon → Taxon → ℚ)
    (K : Finset Taxon) :
    Hits d K ↔ ∀ t ∈ Forbidden d, ¬ t ⊆ (Finset.univ \ K) := by
  exact SingletonObstructions.hits_iff_no_forbidden_subset d K

theorem disjoint_packing_lower_bound
    (M : Finset (Finset Taxon)) (K : Finset Taxon)
    (hsep : ∀ s ∈ M, ∀ t ∈ M, s ≠ t → Disjoint s t)
    (hhit : ∀ s ∈ M, ∃ x, x ∈ s ∧ x ∈ K) :
    M.card ≤ K.card := by
  exact SingletonObstructions.disjoint_packing_lower_bound M K hsep hhit

end SingletonObstructionsChallenge
