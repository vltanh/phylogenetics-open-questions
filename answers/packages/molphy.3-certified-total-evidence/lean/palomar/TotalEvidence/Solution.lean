import TotalEvidence.Defs

open scoped BigOperators
open TotalEvidence
noncomputable section

namespace TotalEvidenceChallenge

/-- Uniform reversals on anchored signed orders give a stochastic transition. -/
theorem inversion_stochastic (n : ℕ) : IsStochastic (inversionMatrix n) := by
  sorry

/-- Lemma 1. A rational lower bound on the Poisson retained count mass. -/
theorem poisson_mass_bound (mu : ℝ) (K : ℕ) (hmu : 0 ≤ mu)
    (hK : mu < (K : ℝ) + 2) :
    lowerMass mu K ≤ poissonRetained mu K := by
  sorry

/-- Lemma 1. The retained mass bound tends to one as the cutoff increases. -/
theorem poisson_mass_limit (mu : ℝ) (hmu : 0 ≤ mu) :
    Filter.Tendsto (lowerMass mu) Filter.atTop (nhds 1) := by
  sorry

/-- Theorem 1. The enclosure after conditioning on bounded counts on every edge. -/
theorem order_enclosure {G E : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℝ) (pi : G → ℝ) (mu : E → ℝ) (cut : E → ℕ) (tree : Tree G E)
    (hA : IsStochastic A) (hpi : IsDistribution pi) (hcut : cutValid mu cut tree) :
    let a := countMass mu cut tree
    let b := truncatedScore A pi mu cut tree
    let r := orderScore A pi mu tree
    a * b ≤ r ∧ r ≤ 1 - a * (1 - b) := by
  sorry

/-- Theorem 1. Nonnegative sequence bounds give a total-likelihood interval. -/
theorem total_enclosure {G E : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℝ) (pi : G → ℝ) (mu : E → ℝ) (cut : E → ℕ) (tree : Tree G E)
    (hA : IsStochastic A) (hpi : IsDistribution pi) (hcut : cutValid mu cut tree)
    (s sLo sHi : ℝ) (hLo : 0 ≤ sLo) (hbetween : sLo ≤ s ∧ s ≤ sHi) (hHi : sHi ≤ 1) :
    let a := countMass mu cut tree
    let b := truncatedScore A pi mu cut tree
    let l := s * orderScore A pi mu tree
    totalLower sLo a b ≤ l ∧ l ≤ totalUpper sHi a b := by
  sorry

/-- Theorem 1. Strict separation certifies a unique maximum. -/
theorem strict_comparison {C : Type*} (l lo hi : C → ℝ) (winner : C)
    (hinside : ∀ j, lo j ≤ l j ∧ l j ≤ hi j)
    (hgap : ∀ j ≠ winner, hi j < lo winner) :
    ∀ j ≠ winner, l j < l winner := by
  intro j hj
  exact lt_of_le_of_lt (hinside j).2 (lt_of_lt_of_le (hgap j hj) (hinside winner).1)

/-- Theorem 2. Refine every edge and narrow sequence intervals to find a strict winner. -/
theorem refined_comparison {C G E : Type*} [Fintype C] [Fintype G] [DecidableEq G]
    (A : Matrix G G ℝ) (pi : C → G → ℝ) (mu : C → E → ℝ) (tree : C → Tree G E)
    (cut : ℕ → C → E → ℕ) (s : C → ℝ) (sLo sHi : ℕ → C → ℝ) (winner : C)
    (hA : IsStochastic A) (hpi : ∀ j, IsDistribution (pi j))
    (hcut : ∀ k j, cutValid (mu j) (cut k j) (tree j))
    (hmass : ∀ j e, e ∈ (tree j).edges → Filter.Tendsto (fun k => cut k j e) Filter.atTop Filter.atTop)
    (hs : ∀ k j, 0 ≤ sLo k j ∧ sLo k j ≤ s j ∧ s j ≤ sHi k j ∧ sHi k j ≤ 1)
    (hwidth : ∀ j, Filter.Tendsto (fun k => sHi k j - sLo k j) Filter.atTop (nhds 0))
    (hbest : ∀ j ≠ winner,
      s j * orderScore A (pi j) (mu j) (tree j) <
        s winner * orderScore A (pi winner) (mu winner) (tree winner)) :
    let a := fun k j => countMass (mu j) (cut k j) (tree j)
    let b := fun k j => truncatedScore A (pi j) (mu j) (cut k j) (tree j)
    ∃ N, ∀ k ≥ N, ∀ j ≠ winner,
      totalUpper (sHi k j) (a k j) (b k j) <
        totalLower (sLo k winner) (a k winner) (b k winner) := by
  sorry

end TotalEvidenceChallenge
