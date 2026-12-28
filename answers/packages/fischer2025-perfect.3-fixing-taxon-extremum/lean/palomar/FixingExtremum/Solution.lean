module

public import FixingExtremum.Main

/-! # Proofs of the Challenge's theorems

Each theorem of `palomar/FixingExtremum/Challenge.lean`, word for word, proved from the library:
`FixingExtremum.Main` for the three main theorems, `FixingExtremum.Closure` for the fixing rule. -/

@[expose] public section

namespace FixingExtremumChallenge

open FixingExtremum

/-- Whatever the order of the fixing steps, when no step applies the family left is the largest
stable subfamily of the family `D₀` they started from. -/
theorem fixing_ends_with_largest_stable {α : Type*} [DecidableEq α] (U : Finset α)
    {D₀ D : Finset (Finset α)} (steps : Relation.ReflTransGen (FixingStep U) D₀ D)
    (done : ∀ D', ¬FixingStep U D D') :
    Stable U D ∧ D ⊆ D₀ ∧ ∀ E ⊆ D₀, Stable U E → E ⊆ D := by
  exact FixingExtremum.fixing_ends_with_largest_stable U steps done

/-- **Fischer and Pott's Conjecture 1.** On a set of `n ≥ 6` taxa, the largest number of covered
quadruples of a decisive collection of loci that is not fixing taxon traceable is
`C(n,4) - (3n - 13)`. -/
theorem fischer_pott_maximum {α : Type*} [DecidableEq α] (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest {m : ℕ | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
        ¬FixingTaxonTraceable U loci ∧ (coveredQuartets U loci).card = m}
      (U.card.choose 4 - (3 * U.card - 13)) := by
  exact FixingExtremum.fischer_pott_maximum U hn

/-- Above the maximum of `fischer_pott_maximum`, a collection is fixing taxon traceable exactly when
it is decisive. -/
theorem dense_fixing_iff {α : Type*} [DecidableEq α] {U : Finset α} {loci : Finset (Finset α)}
    (dense : U.card.choose 4 - (3 * U.card - 13) < (coveredQuartets U loci).card) :
    FixingTaxonTraceable U loci ↔ DecisiveCoverage U loci := by
  exact FixingExtremum.dense_fixing_iff dense

/-- For `k ≥ 3` and `n ≥ k + 2`, the least size of a nonempty stable family of `k`-subsets of a set
of `n` taxa that contains no cut is `3(n - k) - 1`. -/
theorem minimum_stable_deficit {α : Type*} [DecidableEq α] {k : ℕ} (U : Finset α) (hk : 3 ≤ k)
    (hn : k + 2 ≤ U.card) :
    IsLeast {m : ℕ | ∃ D : Finset (Finset α), Uniform k U D ∧ Stable U D ∧ NoCut k U D ∧
        D.Nonempty ∧ D.card = m}
      (3 * (U.card - k) - 1) := by
  exact FixingExtremum.minimum_stable_deficit U hk hn

end FixingExtremumChallenge
