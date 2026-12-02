module

public import RegularCubic.Proof

@[expose] public section

namespace RegularCubicChallenge

open RegularCubic

theorem arities :
    WellFormed binaryParents 2 ∧ ∀ d ≥ 3, WellFormed (regularParents d) d := by
  exact RegularCubic.arities

theorem binary_fiber :
    cubicFiber binaryParents 2 6 9 =
      {((0, 0), (0, 0), (6, 9)), ((2, 3), (2, 3), (2, 3))} := by
  exact RegularCubic.binary_fiber

theorem regular_fiber (d : ℕ) (hd : 3 ≤ d) :
    cubicFiber (regularParents d) d 9 (9 * d - 3) =
      {t | t = ((3, 3*d-1), (3, 3*d-1), (3, 3*d-1)) ∨
        ∃ r : ℕ, r ≤ 2 ∧ t = ((0, 0), (4, 4*d-3+r), (5, 5*d-r))} := by
  exact RegularCubic.regular_fiber d hd

theorem cubic_obstruction (𝕜 : Type*) [Field 𝕜] :
    Ideal.span (lowDegree binaryParents 𝕜) ≠ toricIdeal binaryParents 𝕜 ∧
      ∀ d ≥ 3, Ideal.span (lowDegree (regularParents d) 𝕜) ≠
        toricIdeal (regularParents d) 𝕜 := by
  exact RegularCubic.cubic_obstruction 𝕜

end RegularCubicChallenge
