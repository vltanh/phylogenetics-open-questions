module

public import JcCritical.Defs

set_option autoImplicit false

public section

namespace JcCritical

open scoped BigOperators
open Classical

theorem jc_row_sum (p : ℝ) (a : State) : ∑ b, jc p a b = 1 := by
  sorry

theorem tree_law_total (i : Topology) (p : Leaf → ℝ) (a : ℝ) :
    ∑ y, treeLaw i p a y = 1 := by
  sorry

theorem invariant_separation (f z alpha : ℝ) (hz : 0 ≤ z) (hSmall : 32*z ≤ f^2)
    (ha : 0 ≤ alpha) (haMax : alpha ≤ 1/4) :
    let A := f^2-16*z
    let B := f^2+16*z
    let t := 1-4*alpha
    f^4*alpha ≤ A^2*(1-t^2) ∧
      f^4*alpha-64*f^2*z ≤ A^2-t^2*B^2 := by
  sorry

theorem normal_profile_order (b o m₁ m₃ beta : ℝ) (hb : 0 < b) (ho : o < 0)
    (hCauchy : -b ≤ o) (hm₁ : m₁ < 0) (hm₃ : -m₁ < m₃) (hbeta : 0 ≤ beta) :
    let root := (m₃-m₁)/(b-o)
    let first := (max 0 (b*beta + m₁))^2 / (2*b)
    let third := (max 0 (o*beta + m₃))^2 / (2*b)
    0 < root ∧ 0 < b*root + m₁ ∧
      (first < third ↔ beta < root) ∧
      (first = third ↔ beta = root) ∧
      (third < first ↔ root < beta) ∧
      (max 0 (o*beta + m₁))^2 / (2*b) < max first third := by
  sorry

theorem leading_contrast (C : ℝ) (hC : inRange C) :
    let r := C / (1 - 3*C)
    0 < normalContrast r ∧ 0 < mixedContrast r ∧
      mixedContrast r / normalContrast r = leadingBeta C := by
  sorry

theorem leading_benchmark : leadingBeta (1/8) = 1792/57 := by
  sorry

theorem rational_benchmark :
    Benchmark.criticalCoefficients = (1792/57, -73405119954944/43472636937) := by
  sorry

end JcCritical
