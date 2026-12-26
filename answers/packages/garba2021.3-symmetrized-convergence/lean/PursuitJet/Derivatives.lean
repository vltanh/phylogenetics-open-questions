import PursuitJet.Bounds

namespace PursuitJet

/-- Lemma 3.1(a): derivatives of the two logarithmic coordinates. -/
theorem hasDerivAt_rapid {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt rapid (1 / (1 - b ^ 2)) b := by
  unfold rapid
  simpa using!
    Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range 0 hb0 hb1

theorem hasDerivAt_normal {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1) :
    HasDerivAt normal (b / (1 - b ^ 2)) b := by
  have hd : 1 - b ^ 2 ≠ 0 := by
    have h1 : 0 < 1 + b := by linarith
    have h2 : 0 < 1 - b := by linarith
    have : 0 < (1 + b) * (1 - b) := mul_pos h1 h2
    nlinarith
  have h := ((((hasDerivAt_id b).pow 2).const_sub 1).log hd).const_mul (-(1 / 2))
  unfold normal
  convert h using 1 <;> dsimp <;> field_simp [hd] <;> ring

theorem hasDerivAt_coefficient_zero : HasDerivAt coefficient 0 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).div
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1) (by norm_num)
  simpa using! h

/-- Lemma 3.1(b): metric derivative and connection value at the independent forest. -/
theorem hasDerivAt_metricCoefficient_zero : HasDerivAt metricCoefficient 0 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1).div
    ((((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1).pow 2) (by norm_num)
  simpa using! h

/-- Lemma 3.2: the first-order field gives this exact second derivative.
The hypotheses are initial positions and the two first derivatives of a trajectory;
they do not assume its second derivative or the non-collinearity conclusion. -/
theorem field_hasDerivAt {b : ℝ} (hb0 : -1 < b) (hb1 : b < 1)
    {x y : ℝ → ℝ} (hx0 : x 0 = 0) (hy0 : y 0 = b)
    (hx : HasDerivAt x (rapid b) 0)
    (hy : HasDerivAt y (pursuit b 0) 0) :
    HasDerivAt (fun t => field t (x t) (y t)) (acceleration b) 0 := by
  have hbden : 1 - b ^ 2 ≠ 0 := by
    have h1 : 0 < 1 + b := by linarith
    have h2 : 0 < 1 - b := by linarith
    have hmul := mul_pos h1 h2
    nlinarith
  have hpden : 1 + b ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hxrapid : HasDerivAt (fun t => rapid (x t)) (rapid b) 0 := by
    have hr : HasDerivAt rapid 1 (x 0) := by
      rw [hx0]
      simpa using hasDerivAt_rapid (b := 0) (by norm_num) (by norm_num)
    simpa using! hr.comp 0 hx
  have hynormal : HasDerivAt (fun t => normal (y t))
      (b / (1 - b ^ 2) * pursuit b 0) 0 := by
    have hr : HasDerivAt normal (b / (1 - b ^ 2)) (y 0) := by
      rw [hy0]
      exact hasDerivAt_normal hb0 hb1
    exact hr.comp 0 hy
  have hyrapid : HasDerivAt (fun t => rapid (y t))
      (1 / (1 - b ^ 2) * pursuit b 0) 0 := by
    have hr : HasDerivAt rapid (1 / (1 - b ^ 2)) (y 0) := by
      rw [hy0]
      exact hasDerivAt_rapid hb0 hb1
    exact hr.comp 0 hy
  have hxnormal : HasDerivAt (fun t => normal (x t)) 0 0 := by
    have hr : HasDerivAt normal 0 (x 0) := by
      rw [hx0]
      simpa using hasDerivAt_normal (b := 0) (by norm_num) (by norm_num)
    simpa using! hr.comp 0 hx
  have hxcoefficient : HasDerivAt (fun t => coefficient (x t)) 0 0 := by
    have hr : HasDerivAt coefficient 0 (x 0) := by
      rw [hx0]
      exact hasDerivAt_coefficient_zero
    simpa using! hr.comp 0 hx
  have hinside := (hyrapid.sub hxrapid).add (hx.mul (hynormal.sub hxnormal))
  have hnum := hxcoefficient.mul hinside
  have hfull := hnum.div ((hasDerivAt_id (0 : ℝ)).const_sub 1) (by norm_num)
  convert hfull using 1 <;> try rfl
  all_goals
    try simp only [hx0, hy0, rapid_zero, normal_zero, coefficient_zero, zero_mul,
      mul_zero, zero_add, add_zero, sub_zero, mul_one, one_mul, zero_sub,
      one_pow, div_one]
  all_goals
    try simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.div_apply, id_eq, hx0, hy0, field, pursuit, coefficient, acceleration, rapid_zero, normal_zero]
    field_simp [hbden, hpden]
    <;> ring

/-- Theorem 3.3: the obstruction can be read directly from the differentiated fields. -/
theorem derivative_wedge_pos {b : ℝ} (hb : 0 < b) (hb8 : b ≤ 1 / 8)
    {x₁ y₁ x₂ y₂ : ℝ → ℝ}
    (hx₁0 : x₁ 0 = 0) (hy₁0 : y₁ 0 = b)
    (hx₂0 : x₂ 0 = 0) (hy₂0 : y₂ 0 = 2 * b)
    (hx₁ : HasDerivAt x₁ (rapid b) 0)
    (hy₁ : HasDerivAt y₁ (pursuit b 0) 0)
    (hx₂ : HasDerivAt x₂ (rapid (2 * b)) 0)
    (hy₂ : HasDerivAt y₂ (pursuit (2 * b) 0) 0) :
    0 < rapid b * deriv (fun t => field t (x₂ t) (y₂ t)) 0 -
      rapid (2 * b) * deriv (fun t => field t (x₁ t) (y₁ t)) 0 := by
  rw [(field_hasDerivAt (show -1 < b by linarith) (show b < 1 by linarith)
        hx₁0 hy₁0 hx₁ hy₁).deriv,
      (field_hasDerivAt (show -1 < 2 * b by linarith) (show 2 * b < 1 by linarith)
        hx₂0 hy₂0 hx₂ hy₂).deriv]
  exact wedge_pos hb hb8

end PursuitJet
