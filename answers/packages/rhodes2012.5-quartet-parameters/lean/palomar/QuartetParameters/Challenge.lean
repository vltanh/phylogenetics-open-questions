import QuartetParameters.Defs

open QuartetParameters
open scoped BigOperators

namespace QuartetParametersChallenge

theorem rank_one_span (n q : ℕ) (hq : 2 ≤ q) (hn : n ≤ (q - 1)^2) :
    ∃ exceptional : MvPolynomial (Fin n × Bool × Fin q) ℂ,
      (∃ p : Factors n q, normalizedFactors p ∧ MvPolynomial.eval p exceptional ≠ 0) ∧
      ∀ p : Factors n q, normalizedFactors p → MvPolynomial.eval p exceptional ≠ 0 →
        LinearIndependent ℂ (productMatrix p) ∧
        ∀ B : Matrix (Fin q) (Fin q) ℂ,
          B ∈ Submodule.span ℂ (Set.range (productMatrix p)) → B.rank = 1 →
          ∃ j : Fin n, ∃ c : ℂ, c ≠ 0 ∧ B = c • productMatrix p j := by
  sorry

theorem repeated_global (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hn : r*q ≤ (q - 1)^2) (s : Split) :
    Generic (q := q) (r := r) (fun θ =>
      ∀ a ∈ mixedLawFiber (fun _ => s) θ, labelEquivalent (fun _ => s) θ a) := by
  sorry

theorem distinct_finite_local (q : ℕ) (hq : 3 ≤ q)
    (trees : Fin 2 → Split) (h : trees 0 ≠ trees 1) :
    Generic (q := q) (r := 2) (localFinite trees) := by
  sorry

theorem ternary_finite_local (trees : Fin 2 → Split) :
    Generic (q := 3) (r := 2) (localFinite trees) := by
  sorry

theorem binary_local_dimension (trees : Fin 2 → Split) :
    Generic (q := 2) (r := 2) (fun θ => localFiberDimension trees θ 8) := by
  sorry

end QuartetParametersChallenge
