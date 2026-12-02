module

public import RegularCubic.Model

@[expose] public section

namespace RegularCubic

/-- The supplied parent lists form rooted trees whose nonleaves all have the stated arity. -/
theorem arities :
    WellFormed binaryParents 2 ∧ ∀ d ≥ 3, WellFormed (regularParents d) d := by
  sorry

/-- Theorem 1, the complete cubic fiber of the 19-vertex binary tree. -/
theorem binary_fiber :
    cubicFiber binaryParents 2 6 9 =
      {((0, 0), (0, 0), (6, 9)), ((2, 3), (2, 3), (2, 3))} := by
  -- Descending sets force root-closed ones and yield the table of maximum j values.
  sorry

/-- Theorem 2, the complete cubic fibers for arbitrary fixed arity at least three. -/
theorem regular_fiber (d : ℕ) (hd : 3 ≤ d) :
    cubicFiber (regularParents d) d 9 (9 * d - 3) =
      {t | t = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
        ∃ r : ℕ, r ≤ 2 ∧ t = ((0, 0), (4, 4*d-3+r), (5, 5*d-r))} := by
  -- Enumerate the possible internal counts and distribute the two units of slack.
  sorry

/-- Theorem 3, generators of degree at most two fail in the full state rings. -/
theorem cubic_obstruction (𝕜 : Type*) [Field 𝕜] :
    Ideal.span (lowDegree binaryParents 𝕜) ≠ toricIdeal binaryParents 𝕜 ∧
      ∀ d ≥ 3, Ideal.span (lowDegree (regularParents d) 𝕜) ≠
        toricIdeal (regularParents d) 𝕜 := by
  -- Collapse equal transition columns. The coefficient of the isolated
  -- monomial kills all multiples of low-degree relations in the cubic grade.
  sorry

end RegularCubic
