import CertifiedStopping.Sequential

namespace CertifiedStopping
open scoped BigOperators

theorem star_path_center (a c : ℝ) (hc : 0 < c) :
    starMix (starMix (.a, a) (.b, a) (1 / 2)) (.c, c) (1 / 3) = (.c, c / 3) := by
  have hzero : (1 - (1 / 2 : ℝ)) * a - (1 / 2 : ℝ) * a = 0 := by ring
  have hneg : ¬0 ≤ (1 - (1 / 3 : ℝ)) * 0 - (1 / 3 : ℝ) * c := by linarith
  have hinner : starMix (.a, a) (.b, a) (1 / 2) = (.a, 0) := by
    simp only [starMix, show Ray.a ≠ Ray.b by decide, ite_false, hzero, le_refl, ite_true]
  rw [hinner]
  simp only [starMix, show Ray.a ≠ Ray.c by decide, ite_false, hneg]
  congr 1
  ring

theorem star_path_credit (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ((1 / 2 : ℝ) * starDist (.a, a) (.b, a) ^ 2 +
        (2 / 3 : ℝ) * starDist starOrigin (.c, c) ^ 2) / 3 = starL a c := by
  simp [starDist, starOrigin, starL]
  <;> ring

/-- The target objective is minimized at the actual tripod origin, including the boundary ray. -/
theorem star_risk_increment (a c r : ℝ) (hc : c ≠ 0) :
    risk starDist (starP a c) (.a, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.b, r) - risk starDist (starP a c) starOrigin =
        r ^ 2 + 4 * a * r / 3 ∧
    risk starDist (starP a c) (.c, r) - risk starDist (starP a c) starOrigin = r ^ 2 := by
  constructor
  · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
    <;> field_simp [hc]
    <;> ring
  · constructor
    · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
      <;> field_simp [hc]
      <;> ring
    · simp [risk, starP, starNodes, starDist, starOrigin, Fin.sum_univ_succ, sq_abs]
      <;> field_simp [hc]
      <;> ring

theorem star_population_minimum (a c : ℝ) (ha : 0 ≤ a) (hc : c ≠ 0)
    (z : StarPoint) (hz : 0 ≤ z.2) :
    risk starDist (starP a c) starOrigin ≤ risk starDist (starP a c) z := by
  rcases z with ⟨page, r⟩
  have h := star_risk_increment a c r hc
  have hprod : 0 ≤ a * r := mul_nonneg ha hz
  cases page <;> dsimp at * <;> nlinarith [sq_nonneg r]

theorem star_law (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsLaw (starP a c) ∧ IsLaw (starQ a c) := by
  have hn : 0 ≤ c - 2 * a := by linarith
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [starP] <;> positivity
    · simp [starP, Fin.sum_univ_succ]
      <;> field_simp [ne_of_gt hc]
      <;> ring
  · constructor
    · intro i
      fin_cases i <;> norm_num [starQ]
    · norm_num [starQ, Fin.sum_univ_succ]

theorem star_plan_coupling (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (hac : 2 * a ≤ c) :
    IsCoupling (starP a c) (starQ a c) (starPlan a c) := by
  have hn : 0 ≤ c - 2 * a := by linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [starPlan] <;> positivity
  · constructor
    · intro i
      fin_cases i <;> norm_num [starPlan, starP, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [starPlan, starQ, Fin.sum_univ_succ]
      <;> field_simp [ne_of_gt hc]
      <;> ring

theorem star_transport_cost (a c : ℝ) (hc : c ≠ 0) :
    transportCost starDist (starP a c) (starQ a c) (starPlan a c) = (c - 2 * a) / 3 := by
  simp [transportCost, starPlan, starP, starQ, starNodes, starDist,
    starOrigin, Fin.sum_univ_succ]
  <;> field_simp [hc]
  <;> ring

theorem star_radial_lipschitz (x y : StarPoint) (hx : 0 ≤ x.2) (hy : 0 ≤ y.2) :
    y.2 - x.2 ≤ starDist x y := by
  by_cases h : x.1 = y.1
  · simp only [starDist, if_pos h]
    simpa only [abs_sub_comm] using (le_abs_self (y.2 - x.2))
  · simp only [starDist, if_neg h]
    linarith

theorem star_nodes_valid (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (i : Fin 4) :
    0 ≤ (starNodes a c i).2 := by
  fin_cases i <;> simp [starNodes, starOrigin] <;> assumption

/-- No other coupling has smaller cost: the radial coordinate is an explicit dual witness. -/
theorem star_transport_optimal (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (π : Fin 4 → Fin 4 → ℝ) (hπ : IsCoupling (starP a c) (starQ a c) π) :
    (c - 2 * a) / 3 ≤ transportCost starDist (starP a c) (starQ a c) π := by
  have h := coupling_potential_lower starDist (starP a c) (starQ a c) π hπ
    (fun z : StarPoint => z.2) (by
      intro i j
      exact star_radial_lipschitz _ _ (star_nodes_valid a c ha hc.le i)
        (star_nodes_valid a c ha hc.le j))
  convert h using 1
  simp [starP, starQ, starNodes, starOrigin, Fin.sum_univ_succ]
  <;> field_simp [ne_of_gt hc]
  <;> ring

theorem star_gap_value (a c : ℝ) :
    risk starDist (starQ a c) (.c, c / 3) - starL a c = 4 * a * c / 9 := by
  simp [risk, starQ, starNodes, starDist, starOrigin, starL, Fin.sum_univ_succ, sq_abs]
  <;> ring

theorem star_sharp_radius (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    certificateRadius (4 * a * c / 9) ((c - 2 * a) / 3) = c / 3 := by
  have he : ((c - 2 * a) / 3) ^ 2 + 2 * (4 * a * c / 9) = ((c + 2 * a) / 3) ^ 2 := by ring
  unfold certificateRadius
  rw [he, Real.sqrt_sq (show 0 ≤ (c + 2 * a) / 3 by positivity)]
  ring

theorem star_positive_path_mass (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    0 < (starP a c).weight 0 * (starP a c).weight 1 * (starP a c).weight 2 := by
  norm_num [starP]
  positivity

/-- Every strictly positive gap and nonnegative transport value is attained by this family. -/
theorem all_pairs_attained (g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2 * a ≤ c ∧
      4 * a * c / 9 = g ∧ (c - 2 * a) / 3 = w ∧ c / 3 = certificateRadius g w := by
  let r := certificateRadius g w
  have hr : 0 ≤ r := radius_nonneg hw
  have hge : w ≤ r := radius_ge_transport hg.le hw
  have hq : 2 * r ^ 2 = g + 2 * r * w := radius_quadratic hg.le
  have hgt : w < r := by
    by_contra h
    have : r = w := le_antisymm (le_of_not_gt h) hge
    rw [this] at hq
    nlinarith
  refine ⟨3 * (r - w) / 2, 3 * r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · nlinarith
  · ring
  · ring

/-- Boundary gap zero: the two-point law is sharp and its sampled atom has positive mass. -/
theorem line_risk_identity (w z : ℝ) :
    risk (fun x y : ℝ => |x - y|) (lineP w) z = z ^ 2 + w ^ 2 := by
  simp [risk, lineP, Fin.sum_univ_succ, sq_abs]
  <;> ring

theorem line_mean (w : ℝ) : IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 := by
  intro z
  rw [line_risk_identity, line_risk_identity]
  nlinarith [sq_nonneg z]

theorem line_plan (w : ℝ) : IsCoupling (lineP w) (lineQ w) (linePlan w) := by
  constructor
  · intro i j
    norm_num [linePlan]
  · constructor
    · intro i
      fin_cases i <;> norm_num [linePlan, lineP, Fin.sum_univ_succ]
    · intro j
      fin_cases j <;> norm_num [linePlan, lineQ, Fin.sum_univ_succ]

theorem line_cost (w : ℝ) (hw : 0 ≤ w) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) (linePlan w) = w := by
  have hneg : -w - w ≤ 0 := by linarith
  simp [transportCost, lineP, lineQ, linePlan, Fin.sum_univ_succ, abs_of_nonpos hneg]
  <;> ring

theorem radius_zero_gap (w : ℝ) (hw : 0 ≤ w) : certificateRadius 0 w = w := by
  simp [certificateRadius, Real.sqrt_sq hw]
  <;> ring

/-- The positive-gap extremizer, including its actual objective, distance and optimal transport. -/
theorem positive_gap_sharp_example (g w : ℝ) (hg : 0 < g) (hw : 0 ≤ w) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ 2 * a ≤ c ∧
      IsLaw (starP a c) ∧ IsLaw (starQ a c) ∧
      (∀ z : StarPoint, 0 ≤ z.2 →
        risk starDist (starP a c) starOrigin ≤ risk starDist (starP a c) z) ∧
      IsCoupling (starP a c) (starQ a c) (starPlan a c) ∧
      transportCost starDist (starP a c) (starQ a c) (starPlan a c) = w ∧
      (∀ π : Fin 4 → Fin 4 → ℝ, IsCoupling (starP a c) (starQ a c) π →
        w ≤ transportCost starDist (starP a c) (starQ a c) π) ∧
      starMix (starMix (.a, a) (.b, a) (1 / 2)) (.c, c) (1 / 3) = (.c, c / 3) ∧
      risk starDist (starQ a c) (.c, c / 3) - starL a c = g ∧
      starDist (.c, c / 3) starOrigin = certificateRadius g w ∧
      0 < (starP a c).weight 0 * (starP a c).weight 1 * (starP a c).weight 2 := by
  rcases all_pairs_attained g w hg hw with ⟨a, c, ha, hc, hac, hgap, hcost, herr⟩
  have hlaw := star_law a c ha.le hc hac
  refine ⟨a, c, ha, hc, hac, hlaw.1, hlaw.2, ?_,
    star_plan_coupling a c ha.le hc hac, ?_, ?_, star_path_center a c hc, ?_, ?_,
    star_positive_path_mass a c ha hc⟩
  · intro z hz
    exact star_population_minimum a c ha.le (ne_of_gt hc) z hz
  · exact (star_transport_cost a c (ne_of_gt hc)).trans hcost
  · intro π hπ
    rw [← hcost]
    exact star_transport_optimal a c ha.le hc π hπ
  · exact (star_gap_value a c).trans hgap
  · simpa [starDist, starOrigin] using herr

theorem line_law (w : ℝ) : IsLaw (lineP w) ∧ IsLaw (lineQ w) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [lineP]
    · norm_num [lineP, Fin.sum_univ_succ]
  · constructor
    · intro i
      fin_cases i <;> norm_num [lineQ]
    · norm_num [lineQ, Fin.sum_univ_succ]

/-- A singleton empirical law forces the entire transport plan. -/
theorem line_all_coupling_cost (w : ℝ) (hw : 0 ≤ w)
    (π : Fin 2 → Fin 1 → ℝ) (hπ : IsCoupling (lineP w) (lineQ w) π) :
    transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w := by
  have hplan : π = linePlan w := by
    funext i j
    have hrow := hπ.2.1 i
    fin_cases j
    fin_cases i <;> simpa [lineP, linePlan, Fin.sum_univ_succ] using hrow
  rw [hplan]
  exact line_cost w hw

/-- The zero-gap boundary has an actual mean, unique optimal transport and a possible sample. -/
theorem zero_gap_sharp_example (w : ℝ) (hw : 0 ≤ w) :
    IsLaw (lineP w) ∧ IsLaw (lineQ w) ∧
    IsMean (fun x y : ℝ => |x - y|) (lineP w) 0 ∧
    IsCoupling (lineP w) (lineQ w) (linePlan w) ∧
    (∀ π : Fin 2 → Fin 1 → ℝ, IsCoupling (lineP w) (lineQ w) π →
      transportCost (fun x y : ℝ => |x - y|) (lineP w) (lineQ w) π = w) ∧
    risk (fun x y : ℝ => |x - y|) (lineQ w) w - 0 = 0 ∧
    |w - 0| = certificateRadius 0 w ∧ 0 < (lineP w).weight 0 := by
  refine ⟨(line_law w).1, (line_law w).2, line_mean w, line_plan w,
    line_all_coupling_cost w hw, ?_, ?_, ?_⟩
  · simp [risk, lineQ, Fin.sum_univ_succ]
  · simp [radius_zero_gap w hw, abs_of_nonneg hw]
  · norm_num [lineP]

end CertifiedStopping
