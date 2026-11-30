import CastlesBias.Defs

namespace CastlesBias
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
noncomputable section

theorem survival_bounds {s : ℝ} (hs : 0 < s) :
    0 < survival s ∧ survival s < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

theorem H_pos {s : ℝ} (hs : 0 < s) : 0 < H s := by
  have h := Real.add_one_lt_exp (x := -s) (by linarith : -s ≠ 0)
  dsimp [H, survival]
  linarith

theorem survival_tangent {s : ℝ} (hs : 0 < s) :
    s * survival s < 1 - survival s := by
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (ne_of_gt hs))
    (survival_bounds hs).1
  have he : survival s * Real.exp s = 1 := by
    rw [survival, ← Real.exp_add]
    simp
  rw [he] at h
  nlinarith

theorem q_bounds {p : Parameters} (hp : Valid p) : 0 < q p ∧ q p < 1 := by
  have hx := survival_bounds hp.1
  have hy := survival_bounds hp.2.1
  dsimp [q, x, y]
  constructor
  · exact mul_pos hx.1 hy.1
  · have h := mul_lt_mul_of_pos_left hy.2 hx.1
    nlinarith

theorem denominator_pos {p : Parameters} (hp : Valid p) : 0 < D p := by
  have hq := (q_bounds hp).2
  dsimp [D]
  linarith

theorem depth_pos {p : Parameters} (hp : Valid p) : 0 < depth p := by
  exact add_pos hp.1 hp.2.1

theorem internal_pos {p : Parameters} (hp : Valid p) : 0 < trueInternal p := by
  exact add_pos (mul_pos hp.2.2.1 hp.1) (mul_pos hp.2.2.2.1 hp.2.1)

theorem U_pos {p : Parameters} (hp : Valid p) : 0 < U p := by
  have hx := survival_bounds hp.1
  have hy := survival_bounds hp.2.1
  rcases hp with ⟨hs, ht, ha, hb, hc, _⟩
  dsimp [U, x, y]
  exact add_pos (add_pos (mul_pos ha (H_pos hs)) (mul_pos hb (H_pos ht)))
    (mul_pos (mul_pos hc (sub_pos.mpr hx.2)) (sub_pos.mpr hy.2))

theorem delta_pos {p : Parameters} (hp : Valid p) : 0 < deltaInner p := by
  exact div_pos (mul_pos (by norm_num) (U_pos hp)) (denominator_pos hp)

theorem matching_probability_bounds {p : Parameters} (hp : Valid p) :
    0 < matchProbability p ∧ matchProbability p < 1 := by
  have hq := q_bounds hp
  dsimp [matchProbability]
  constructor <;> linarith

theorem q_exp (p : Parameters) : q p = Real.exp (-depth p) := by
  simp only [q, x, y, survival, depth, ← Real.exp_add]
  congr 1
  ring

theorem population_log_depth (p : Parameters) :
    -Real.log (1 - (1 - q p)) = depth p := by
  have he : 1 - (1 - q p) = q p := by ring
  rw [he, q_exp, Real.log_exp]
  ring

theorem original_internal_formula {p : Parameters} (hp : Valid p) :
    (3 * x p * (p.a - p.c) + p.c * q p + 3 * y p * (p.b - p.c) +
      3 * (p.a * p.s + p.b * p.t - p.a - p.b + 2 * p.c)) / D p =
        matchMean p .inner := by
  have hd := ne_of_gt (denominator_pos hp)
  dsimp [matchMean, nonmatchMean, meanDifference, deltaInner, U, H]
  field_simp [hd]
  dsimp [D, q, x, y]
  ring

theorem original_left_formula {p : Parameters} (hp : Valid p) :
    p.la + (q p * (-6 * p.a * p.s - 7 * p.c) +
      9 * ((1 - x p) * p.a + p.c * x p)) / (3 * D p) =
        matchMean p .a := by
  have hd := ne_of_gt (denominator_pos hp)
  dsimp [matchMean, nonmatchMean, meanDifference, deltaLeft, H]
  field_simp [hd]
  dsimp [D, x]
  ring

theorem internal_mean_gap {p : Parameters} (hp : Valid p) :
    nonmatchMean p .inner < matchMean p .inner := by
  have h := delta_pos hp
  change p.c < p.c + deltaInner p
  linarith

theorem log_two_bounds : (2 : ℝ) / 3 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · have h := Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num)
    norm_num at h ⊢
    exact h
  · have h := Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h

theorem witness_valid {r : ℝ} (hr : 0 < r) : Valid (witness r) := by
  have hl : 0 < Real.log 2 := by have := log_two_bounds.1; linarith
  exact ⟨hl, hl, hr, hr, by norm_num [witness], by norm_num [witness],
    by norm_num [witness], by norm_num [witness], by norm_num [witness]⟩

theorem witness_survival (r : ℝ) :
    x (witness r) = 1 / 2 ∧ y (witness r) = 1 / 2 := by
  have h : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  exact ⟨h, h⟩

theorem witness_values (r : ℝ) :
    trueInternal (witness r) = 2 * r * Real.log 2 ∧
    deltaInner (witness r) = (12 * r * Real.log 2 - 6 * r) / 5 + 3 / 10 := by
  rcases witness_survival r with ⟨hx, hy⟩
  constructor
  · dsimp [trueInternal, witness]
    ring
  · dsimp [deltaInner, U, D, q]
    rw [hx, hy]
    have hH : H (Real.log 2) = Real.log 2 - 1 / 2 := by
      dsimp [H, survival]
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      ring
    norm_num [witness, hH]
    ring

end
end CastlesBias
