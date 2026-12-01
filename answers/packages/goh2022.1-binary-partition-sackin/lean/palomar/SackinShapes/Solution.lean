module
public import SackinShapes.Results
public section

namespace SackinShapesChallenge
open SackinShapes
open scoped BigOperators

theorem shapes_exact (n : ℕ) (t : Shape) :
    t ∈ shapes n ↔ t.canonical = t ∧ t.leaves = n := SackinShapes.shapes_exact n t

theorem total_formula (n : ℕ) (hn : 1 ≤ n) :
    (actualTotal n : ℚ) = closedTotal n := SackinShapes.total_formula n hn

theorem product_coefficient (s k : ℕ) (h : ℕ → ℤ) (hSupport : ∀ i, k ≤ i → h i = 0)
    (u : ℕ → (PowerSeries ℚ)ˣ)
    (hu : ∀ i q, PowerSeries.coeff q (u i : PowerSeries ℚ) = shapeUnitCoeff i q) :
    PowerSeries.coeff s
      (↑(∏ i ∈ Finset.range k, (u i) ^ (-(h i))) : PowerSeries ℚ) =
      closedCoeff s h := SackinShapes.product_coefficient s k h hSupport u hu

theorem profile_formula (n d : ℕ) (hn : 1 ≤ n) :
    (actualProfile n d : ℚ) = closedProfile n d := SackinShapes.profile_formula n d hn

end SackinShapesChallenge
