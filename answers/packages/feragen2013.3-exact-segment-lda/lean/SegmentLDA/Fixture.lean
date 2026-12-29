import SegmentLDA.Reduction

namespace SegmentLDA
open scoped BigOperators

 theorem fixture_moments :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let X := fun i => clip (23/3) 9 (A i)
    let Y := fun i => clip (23/3) 9 (B i)
    mean X = 74/9 ∧ mean Y = 70/9 ∧
      contrast X Y ^ 2 = 16/81 ∧ scatter X + scatter Y = 28/27 ∧
      fisher X Y = 4/21 := by
  norm_num [mean, scatter, contrast, fisher, clip, Fin.sum_univ_succ]

/-- Every possible pair of distinct observed coordinates in the fixture is
checked exactly. The continuous optimum exceeds their common upper bound. -/
 theorem fixture_observed_endpoints :
    let A : Fin 3 → ℝ := ![4,8,9]
    let B : Fin 3 → ℝ := ![2,5,8]
    let points : Fin 5 → ℝ := ![2,4,5,8,9]
    ∀ i j : Fin 5, i < j →
      fisher (fun k => clip (points i) (points j) (A k))
        (fun k => clip (points i) (points j) (B k)) ≤ 1/6 := by
  intro A B points i j hij
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, points, mean, scatter, contrast, fisher, clip, Fin.sum_univ_succ] at *

end SegmentLDA
