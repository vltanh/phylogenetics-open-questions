module
public import SackinShapes.Defs
public section
namespace SackinShapes
open scoped BigOperators

/-- The height bound loses no binary shapes of the specified size. -/
theorem shapes_exact (n : ℕ) (t : Shape) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := by
  sorry

/-- Theorem 1. The sum of leaf depths over all unordered shapes. -/
theorem total_formula (n : ℕ) (hn : 1 ≤ n) :
    (actualTotal n : ℚ) = closedTotal n := by
  sorry

/-- Lemma 2. The supplied units represent precisely 1 − B(z^(2^i)). -/
theorem product_coefficient (s k : ℕ) (h : ℕ → ℤ) (hSupport : ∀ i, k ≤ i → h i = 0)
    (u : ℕ → (PowerSeries ℚ)ˣ)
    (hu : ∀ i q, PowerSeries.coeff q (u i : PowerSeries ℚ) = shapeUnitCoeff i q) :
    PowerSeries.coeff s
      (↑(∏ i ∈ Finset.range k, (u i) ^ (-(h i))) : PowerSeries ℚ) =
      closedCoeff s h := by
  sorry

/-- Theorem 3. The leaf profile counts occurrences, including both symmetric leaves. -/
theorem profile_formula (n d : ℕ) (hn : 1 ≤ n) :
    (actualProfile n d : ℚ) = closedProfile n d := by
  sorry

end SackinShapes
