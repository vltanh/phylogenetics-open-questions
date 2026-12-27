import TripleGain.Defs

namespace TripleGain

/-- For a resolved rooted triple, the three pair distances are 2u, 2v, 2v.
    This is the arithmetic part of the tree semi-perimeter identity. -/
theorem resolved_semiperimeter (u v : ℝ) :
    (2 * u + 2 * v + 2 * v) / 2 = tripleEval u v := by
  unfold tripleEval
  ring

theorem unresolved_semiperimeter (v : ℝ) :
    tripleEval v v = 3 * v := by
  unfold tripleEval
  ring

/-- Adding a subtree outside the base makes the incremental cost u+v. -/
theorem padded_increment (u v c : ℝ) :
    c + tripleEval u v - v = c + u + v := by
  unfold tripleEval
  ring

/-- The triangle and bridge are a basis for both coefficients 2 and 1,
    and, more generally, every c not equal to 0 or -1. -/
theorem baseEval_injective (c : ℝ) (hc : c ≠ 0) (hp : c + 1 ≠ 0) :
    Function.Injective (baseEval c) := by
  intro x y he
  have h0 := congrFun he (0 : Fin 4)
  have h1 := congrFun he (1 : Fin 4)
  have h2 := congrFun he (2 : Fin 4)
  have h3 := congrFun he (3 : Fin 4)
  change x 0 + c * x 3 = y 0 + c * y 3 at h0
  change x 2 + c * x 3 = y 2 + c * y 3 at h1
  change x 0 + c * x 2 = y 0 + c * y 2 at h2
  change x 1 + c * x 2 = y 1 + c * y 2 at h3
  have hx2 : (c + 1) * (x 2 - y 2) = 0 := by
    nlinarith only [h0, h1, h2]
  have e2 : x 2 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp hx2).resolve_left hp)
  have hx3 : c * (x 3 - y 3) = 0 := by nlinarith only [h1, e2]
  have e3 : x 3 = y 3 := sub_eq_zero.mp ((mul_eq_zero.mp hx3).resolve_left hc)
  have e0 : x 0 = y 0 := by rw [e3] at h0; exact add_right_cancel h0
  have e1 : x 1 = y 1 := by rw [e2] at h3; exact add_right_cancel h3
  funext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem base_counterexample_values (c : ℝ) :
    baseEval c baseHeights = alternateEval c alternateHeights := by
  funext i
  fin_cases i <;> norm_num [baseEval, alternateEval, baseHeights, alternateHeights]

theorem counterexample_three_values :
    baseEval 2 baseHeights = ![9, 11, 7, 7] := by
  funext i
  fin_cases i <;> norm_num [baseEval, baseHeights]

theorem counterexample_padded_values :
    baseEval 1 baseHeights = ![5, 7, 4, 4] := by
  funext i
  fin_cases i <;> norm_num [baseEval, baseHeights]

end TripleGain
