module
public import UniversalFive.Results
public section
namespace UniversalFiveChallenge
open Finset
open scoped Classical BigOperators
open UniversalFive

/-- Lemma 1, universality lifts through a labelled restriction. -/
theorem restriction_upward {n m k : ℕ} (T : Profile n) (f : Fin m ↪ Fin n)
    (hT : binary T) (h : universal k (restrict T f)) : universal k T := by
  exact UniversalFive.restriction_upward T f hT h

/-- Theorem 2, exact restriction criterion using the 19 tabulated shapes. -/
theorem minimal_host_classification {n : ℕ} (T : Profile n) (hn : 5 ≤ n)
    (hT : binary T) : universal 5 T ↔ ∃ H ∈ minimalFive, contains T H := by
  exact UniversalFive.minimal_host_classification T hn hT

/-- Theorem 2, universality and restriction minimality of each listed host. -/
theorem listed_minimal (H : Shape) (h : H ∈ minimalFive) :
    universal 5 (profileOf H) ∧ ∀ (m : ℕ) (f : Fin m ↪ Fin H.leaves),
      m < H.leaves → ¬ universal 5 (restrict (profileOf H) f) := by
  exact UniversalFive.listed_minimal H h

/-- Theorem 2, exact existential host threshold. -/
theorem first_host (n : ℕ) : hasHost 5 n ↔ 11 ≤ n := by
  exact UniversalFive.first_host n

/-- Theorem 2, exact universal-pair threshold. -/
theorem all_hosts (n : ℕ) : everyHost 5 n ↔ 13 ≤ n := by
  exact UniversalFive.all_hosts n

/-- Corollary 3, uniformly feasible retention under arbitrary gene taxon sets. -/
theorem terrace_characterization {n r : ℕ} (T : Profile n) (hT : binary T)
    (m : Fin r → ℕ) (f : ∀ i, Fin (m i) ↪ Fin n) (hm : ∀ i, 5 ≤ m i) :
    geneGuarantee T m f 5 ↔ ∀ i, ∃ H ∈ minimalFive, contains (restrict T (f i)) H := by
  exact UniversalFive.terrace_characterization T hT m f hm

/-- Section 4, explicit six-agreement avoiders on all 17-leaf host shapes. -/
theorem six_lower (n : ℕ) (hn : n < 18) : ¬ hasHost 6 n := by
  exact UniversalFive.six_lower n hn

/-- Proposition 4, necessary strict fixed-host counting inequality. -/
theorem counting_lower {n k : ℕ} (hk : 4 ≤ k) (h : hasHost k n) :
    unrootedCount k < Nat.choose n k := by
  exact UniversalFive.counting_lower hk h

/-- Proposition 4, finite upper bound from Martin and Thatte. -/
theorem caterpillar_upper (k : ℕ) (hk : 4 ≤ k) :
    hasHost k (8^(k-1)+1) := by
  exact UniversalFive.caterpillar_upper k hk

end UniversalFiveChallenge
