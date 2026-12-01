import GreedyTrace.Main

namespace GreedyTraceClaims

open GreedyTrace

theorem bounded_matching_weights {n i : ℕ} (hi : i < n) :
    (n : ℤ) ≤ matchWeight n i ∧ matchWeight n i ≤ 4 * (n : ℤ) := by
  exact GreedyTrace.bounded_matching_weights hi

theorem suffix_minimum {n k : ℕ} (hk : k + 10 ≤ n) (c : Column) :
    Minimum n (suffix n k) c ↔ c = singletonColumn k := by
  exact GreedyTrace.suffix_minimum hk c

theorem quantitative_obstruction (n : ℕ) (hn : 10 ≤ n) :
    (∃ q : ℤ, GreedyRun n (initial n) q) ∧
    (∀ q : ℤ, ControlledRun n (initial n) q → q ≤ 72 * (n : ℤ)) ∧
    cliqueLowerBound n ≤ alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.quantitative_obstruction n hn

theorem ratio_certificate {n : ℕ} {q : ℤ}
    (hrun : ControlledRun n (initial n) q) :
    q * (n.choose 2 : ℤ) ≤ 72 * alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.ratio_certificate hrun

theorem no_constant_factor (K : ℕ) :
    ∃ n : ℕ, 10 ≤ n ∧ (∃ q : ℤ, GreedyRun n (initial n) q) ∧
      ∀ q : ℤ, ControlledRun n (initial n) q →
        (K : ℤ) * q < alignmentScore (cliqueAlignment n) := by
  exact GreedyTrace.no_constant_factor K

end GreedyTraceClaims
