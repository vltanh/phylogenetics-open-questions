import CollapsedClock.Design

namespace CollapsedClock

theorem residual_certificate {u v y z : ℝ} (hu : 0 ≤ u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) (hfy : cubic u v y = 0) :
    |z - y| * u ^ 2 ≤ 2 * |cubic u v z| := by
  have hk := secant_lower_bound hu hy hz
  have hk0 : 0 ≤ secantFactor u y z := by nlinarith [sq_nonneg u]
  have hid := cubic_difference u v y z
  rw [hfy, sub_zero] at hid
  have habs : |cubic u v z| = |z - y| * secantFactor u y z := by
    rw [hid, abs_mul, abs_of_nonneg hk0]
  rw [habs]
  nlinarith [mul_nonneg (abs_nonneg (z - y)) (sub_nonneg.mpr hk)]

theorem bracket_step_width (u v l r : ℝ) :
    (bracketStep u v (l, r)).2 - (bracketStep u v (l, r)).1 = (r - l) / 2 := by
  have hstep : bracketStep u v (l, r) =
      if cubic u v (midpoint l r) ≤ 0 then (midpoint l r, r) else (l, midpoint l r) := rfl
  rw [hstep]
  split_ifs <;> simp [midpoint] <;> ring

theorem bracket_step_sound {u v l r y : ℝ} (hu : 0 < u)
    (hl : u / 2 ≤ l) (hly : l ≤ y) (hyr : y ≤ r) (hfy : cubic u v y = 0) :
    (bracketStep u v (l, r)).1 ≤ y ∧ y ≤ (bracketStep u v (l, r)).2 ∧
    u / 2 ≤ (bracketStep u v (l, r)).1 := by
  have hlr : l ≤ r := le_trans hly hyr
  have hml : l ≤ midpoint l r := by dsimp [midpoint]; linarith
  have hmr : midpoint l r ≤ r := by dsimp [midpoint]; linarith
  have hmlo : u / 2 ≤ midpoint l r := le_trans hl hml
  have hylo : u / 2 ≤ y := le_trans hl hly
  by_cases hs : cubic u v (midpoint l r) ≤ 0
  · have hmy : midpoint l r ≤ y := by
      by_contra hn
      have hm := cubic_strict_mono (v := v) hu hylo hmlo (lt_of_not_ge hn)
      linarith
    simpa only [bracketStep, hs, if_pos, Prod.fst, Prod.snd] using
      (show midpoint l r ≤ y ∧ y ≤ r ∧ u / 2 ≤ midpoint l r from ⟨hmy, hyr, hmlo⟩)
  · have hym : y ≤ midpoint l r := by
      by_contra hn
      have hm := cubic_strict_mono (v := v) hu hmlo hylo (lt_of_not_ge hn)
      linarith
    simpa only [bracketStep, hs, if_false, Prod.fst, Prod.snd] using
      (show l ≤ y ∧ y ≤ midpoint l r ∧ u / 2 ≤ l from ⟨hly, hym, hl⟩)

theorem brackets_width (u v : ℝ) (k : ℕ) :
    (brackets u v k).2 - (brackets u v k).1 =
      (upperEndpoint u - lowerEndpoint u) / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [brackets]
  | succ k ih =>
      rw [brackets, bracket_step_width, ih, pow_succ, div_div]

theorem brackets_contain_root {u v y : ℝ} (hu : 0 < u)
    (hly : lowerEndpoint u ≤ y) (hyu : y ≤ upperEndpoint u)
    (hfy : cubic u v y = 0) (k : ℕ) :
    (brackets u v k).1 ≤ y ∧ y ≤ (brackets u v k).2 ∧
    u / 2 ≤ (brackets u v k).1 := by
  induction k with
  | zero => exact ⟨hly, hyu, le_refl _⟩
  | succ k ih =>
      exact bracket_step_sound hu ih.2.2 ih.1 ih.2.1 hfy

theorem inverse_parameter_enclosure {u l y r : ℝ} (hu : 0 ≤ u)
    (hl0 : 0 < l) (hly : l ≤ y) (hyr : y ≤ r) :
    inverseX u l ≤ inverseX u y ∧ inverseX u y ≤ inverseX u r := by
  have hy0 : 0 < y := lt_of_lt_of_le hl0 hly
  have hr0 : 0 < r := lt_of_lt_of_le hy0 hyr
  have h1 : u / y ≤ u / l := (div_le_div_iff₀ hy0 hl0).mpr
    (by nlinarith [mul_nonneg hu (sub_nonneg.mpr hly)])
  have h2 : u / r ≤ u / y := (div_le_div_iff₀ hr0 hy0).mpr
    (by nlinarith [mul_nonneg hu (sub_nonneg.mpr hyr)])
  dsimp [inverseX]
  exact ⟨by linarith, by linarith⟩

theorem ac_derivative_x (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister z y).ac) (-y / 6 + 2 * y ^ 3 / 9) x := by
  have h1 := (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).const_mul y).div_const 6
  have h2 := (((hasDerivAt_id x).const_mul 2).mul_const (y ^ 3)).div_const 9
  convert h1.add h2 using 1 <;>
    (try funext z) <;> simp [sister] <;> ring

theorem bc_derivative_x (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister z y).bc) (-y / 6 + y ^ 3 / 18) x := by
  have h1 := (((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).const_mul y).div_const 6
  have h2 := ((hasDerivAt_id x).mul_const (y ^ 3)).div_const 18
  convert h1.add h2 using 1 <;>
    (try funext z) <;> simp [sister] <;> ring

theorem ac_derivative_y (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister x z).ac) ((2 - x) / 6 + 2 * x * y ^ 2 / 3) y := by
  have h1 := ((hasDerivAt_id y).mul_const (2 - x)).div_const 6
  have h2 := (((hasDerivAt_id y).pow 3).const_mul (2 * x)).div_const 9
  convert h1.add h2 using 1 <;>
    (try funext z) <;> simp [sister] <;> ring

theorem bc_derivative_y (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister x z).bc) ((2 - x) / 6 + x * y ^ 2 / 6) y := by
  have h1 := ((hasDerivAt_id y).mul_const (2 - x)).div_const 6
  have h2 := (((hasDerivAt_id y).pow 3).const_mul x).div_const 18
  convert h1.add h2 using 1 <;>
    (try funext z) <;> simp [sister] <;> ring

theorem time_ac_derivative_t3 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-s)) (Real.exp (-t2))).ac)
      ((-Real.exp (-t3)) * (-Real.exp (-t2) / 6 + 2 * Real.exp (-t2) ^ 3 / 9)) t3 := by
  have h := (ac_derivative_x (Real.exp (-t3)) (Real.exp (-t2))).comp t3
    (exp_neg_derivative t3)
  simpa [Function.comp_def, mul_comm] using h

theorem time_bc_derivative_t3 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-s)) (Real.exp (-t2))).bc)
      ((-Real.exp (-t3)) * (-Real.exp (-t2) / 6 + Real.exp (-t2) ^ 3 / 18)) t3 := by
  have h := (bc_derivative_x (Real.exp (-t3)) (Real.exp (-t2))).comp t3
    (exp_neg_derivative t3)
  simpa [Function.comp_def, mul_comm] using h

theorem time_ac_derivative_t2 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-t3)) (Real.exp (-s))).ac)
      ((-Real.exp (-t2)) * ((2 - Real.exp (-t3)) / 6 +
        2 * Real.exp (-t3) * Real.exp (-t2) ^ 2 / 3)) t2 := by
  have h := (ac_derivative_y (Real.exp (-t3)) (Real.exp (-t2))).comp t2
    (exp_neg_derivative t2)
  simpa [Function.comp_def, mul_comm] using h

theorem time_bc_derivative_t2 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-t3)) (Real.exp (-s))).bc)
      ((-Real.exp (-t2)) * ((2 - Real.exp (-t3)) / 6 +
        Real.exp (-t3) * Real.exp (-t2) ^ 2 / 6)) t2 := by
  have h := (bc_derivative_y (Real.exp (-t3)) (Real.exp (-t2))).comp t2
    (exp_neg_derivative t2)
  simpa [Function.comp_def, mul_comm] using h

theorem jacobian_formula (x y : ℝ) :
    probabilityJacobian x y = (1 + x) * y ^ 3 / 18 ∧
    timeJacobian x y = x * (1 + x) * y ^ 4 / 18 := by
  constructor <;> dsimp [probabilityJacobian, timeJacobian] <;> ring

theorem jacobian_positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < probabilityJacobian x y ∧ 0 < timeJacobian x y := by
  rw [(jacobian_formula x y).1, (jacobian_formula x y).2]
  constructor <;> positivity

end CollapsedClock
