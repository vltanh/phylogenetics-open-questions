module

public import FixingExtremum.Main

/-! # Proofs of the Challenge's theorems

Each theorem of `palomar/FixingExtremum/Challenge.lean`, word for word, proved from the library:
`FixingExtremum.Main` for the three main theorems, `FixingExtremum.Closure` for the fixing rule. -/

@[expose] public section

namespace FixingExtremumChallenge

open FixingExtremum

/-- What the fixing rule leaves of `D` is the largest stable subfamily of `D`: it is stable,
contained in `D`, and contains every stable subfamily of `D`. -/
theorem terminal_eq_greatest_stable {α : Type*} [DecidableEq α] (U : Finset α)
    (D : Finset (Finset α)) :
    Stable U (terminal U D) ∧ terminal U D ⊆ D ∧
      ∀ E ⊆ D, Stable U E → E ⊆ terminal U D := by
  exact ⟨terminal_stable U D, terminal_subset U D, fun E sub st => stable_subset_terminal sub st⟩

/-- **Fischer and Pott's Conjecture 1.** On a set of `n ≥ 6` taxa, the largest number of covered
quadruples of a decisive collection of loci on which the fixing rule leaves a missing quadruple is
`C(n,4) - (3n - 13)`. -/
theorem fischer_pott_maximum {α : Type*} [DecidableEq α] (U : Finset α) (hn : 6 ≤ U.card) :
    IsGreatest {m : ℕ | ∃ loci : Finset (Finset α), DecisiveCoverage U loci ∧
        ¬Completes U (cover4 U (coveredQuartets U loci)) ∧ (coveredQuartets U loci).card = m}
      (U.card.choose 4 - (3 * U.card - 13)) := by
  exact FixingExtremum.fischer_pott_maximum U hn

/-- Above the maximum of `fischer_pott_maximum`, the fixing rule completes exactly for the
decisive collections. -/
theorem dense_fixing_iff {α : Type*} [DecidableEq α] {U : Finset α} {loci : Finset (Finset α)}
    (dense : U.card.choose 4 - (3 * U.card - 13) < (coveredQuartets U loci).card) :
    Completes U (cover4 U (coveredQuartets U loci)) ↔ DecisiveCoverage U loci := by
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
