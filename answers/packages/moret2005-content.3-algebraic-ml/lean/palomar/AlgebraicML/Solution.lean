import AlgebraicML.Defs

open scoped BigOperators
open AlgebraicML

namespace AlgebraicMLChallenge

/-- Lemma 1: a maximum of positive likelihood is stationary on its positive domain. -/
theorem maximum_stationary {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) (x : Point d) (hx : Maximizes r p m x)
    (hpos : x ∈ positivePart r p m) : x ∈ stationary r p m := by
  sorry

/-- Lemma 1: stationarity permits a finite set of representatives of the likelihood values. -/
theorem algebraic_critical_samples {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) :
    ∃ A : Set (Point d), A.Finite ∧ A ⊆ stationary r p m ∧
      (∀ x ∈ A, ∀ k, IsAlgebraic ℚ (x k)) ∧
      ∀ y ∈ stationary r p m, ∃ x ∈ A, likelihood p m x = likelihood p m y := by
  sorry

/-- The mathematical existence claim used by the exact algorithm of Theorem 3. -/
theorem algebraic_argmax {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) (hc : IsCompact r.carrier) (hne : r.carrier.Nonempty)
    (hnonneg : ∀ x ∈ r.carrier, ∀ j, 0 ≤ evaluate (p j) x) :
    ∃ x, Maximizes r p m x ∧ ∀ k, IsAlgebraic ℚ (x k) := by
  sorry

/-- Theorem 3, selection over a finite collection that represents every stationary value. -/
theorem best_sample {d s : ℕ} (r : Region d) (p : Fin s → Poly d)
    (m : Fin s → ℕ) (A : Set (Point d))
    (hnonneg : ∀ x ∈ r.carrier, ∀ j, 0 ≤ evaluate (p j) x)
    (href : A ⊆ stationary r p m)
    (hsamples : ∀ y ∈ stationary r p m, ∃ x ∈ A, likelihood p m y = likelihood p m x)
    (hwitness : ∃ x ∈ positivePart r p m, Maximizes r p m x)
    (x : Point d) (hx : x ∈ A) (hbest : ∀ y ∈ A, likelihood p m y ≤ likelihood p m x) :
    Maximizes r p m x := by
  sorry

/-- Section 3, the exact two-taxon constant-site example. -/
theorem two_taxon_score (m : ℕ) :
    IsGreatest ((fun p : ℝ => ((1 - p) / 2)^m) '' Set.Icc (0 : ℝ) (1/2))
      ((1/2 : ℝ)^m) := by
  sorry

/-- Section 3, dense representation of the repeated-pattern score needs a large denominator. -/
theorem repeated_score_denominator (m : ℕ) :
    ((1/2 : ℚ)^m).den = 2^m := by
  sorry

end AlgebraicMLChallenge
