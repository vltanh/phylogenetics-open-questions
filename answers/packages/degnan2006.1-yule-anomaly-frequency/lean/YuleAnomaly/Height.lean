import YuleAnomaly.Defs

namespace YuleAnomaly

theorem at_most_one_identity (m : ℕ) (z : ℝ) :
    (1 - z) ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * z * (1 - z) ^ m =
      heightCDF m z := by
  simp only [heightCDF, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem heightCDF_deriv (m : ℕ) (z : ℝ) :
    HasDerivAt (heightCDF (m + 1))
      (-(((m : ℝ) + 1) * ((m : ℝ) + 2) * z * (1 - z) ^ m)) z := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
    exact (hasDerivAt_id' z).const_sub (1 : ℝ)
  have h2 := h1.pow (m + 1)
  have h3 : HasDerivAt (fun x : ℝ => 1 + ((m + 1 : ℕ) : ℝ) * x)
      ((m + 1 : ℕ) : ℝ) z := by
    have h := (hasDerivAt_const z (1 : ℝ)).add
      ((hasDerivAt_id' z).const_mul ((m + 1 : ℕ) : ℝ))
    simpa only [Pi.add_def, zero_add, mul_one] using h
  convert h2.mul h3 using 1 <;> first | rfl | (simp [pow_succ] <;> ring)

theorem heightCDF_antitone (m : ℕ) :
    AntitoneOn (heightCDF m) (Set.Icc (0 : ℝ) 1) := by
  cases m with
  | zero => intro a ha b hb hab; simp [heightCDF]
  | succ m =>
    apply antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    · unfold heightCDF
      fun_prop
    · unfold heightCDF
      fun_prop
    · intro z hz
      have hz' : z ∈ Set.Icc (0 : ℝ) 1 := interior_subset hz
      have hz0 : 0 ≤ z := hz'.1
      rw [(heightCDF_deriv m z).deriv]
      have hpow : 0 ≤ (1 - z) ^ m := pow_nonneg (by linarith [hz'.2]) m
      have hprod : 0 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * z * (1 - z) ^ m := by
        positivity
      linarith

theorem heightCDF_bounds (m : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ heightCDF m z ∧ heightCDF m z ≤ 1 := by
  constructor
  · unfold heightCDF
    have hz0 : 0 ≤ z := hz.1
    have : 0 ≤ 1 - z := by linarith [hz.2]
    positivity
  · have h := heightCDF_antitone m (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) hz hz.1
    simpa [heightCDF] using h

theorem certificate_rate_mono (m : ℕ) {t a b : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    heightCDF m (Real.exp (-a * t)) ≤ heightCDF m (Real.exp (-b * t)) := by
  have hza : Real.exp (-a * t) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [Real.exp_le_one_iff]
      nlinarith
  have hzb : Real.exp (-b * t) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [Real.exp_le_one_iff]
      nlinarith
  apply heightCDF_antitone m hzb hza
  apply Real.exp_le_exp.mpr
  nlinarith

theorem rational_cdf_identity (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    heightCDF m (1 / (1 + a)) = a ^ m * (a + (m : ℝ) + 1) / (1 + a) ^ (m + 1) := by
  have hn : (1 + a : ℝ) ≠ 0 := by linarith
  unfold heightCDF
  have hsub : 1 - 1 / (1 + a) = a / (1 + a) := by field_simp [hn]; ring
  rw [hsub, div_pow, pow_succ]
  field_simp [hn]
  ring

theorem sum_map_mono {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem logarithm_factor_bounds (rs : List ℝ) (h : ∀ r ∈ rs, 0 < r) :
    lowerLog rs ≤ Real.log rs.prod ∧ Real.log rs.prod ≤ upperLog rs := by
  rw [Real.log_list_prod (fun r hr => ne_of_gt (h r hr))]
  constructor
  · exact sum_map_mono rs _ _ (fun r hr => Real.one_sub_inv_le_log_of_pos (h r hr))
  · exact sum_map_mono rs _ _ (fun r hr => Real.log_le_sub_one_of_pos (h r hr))

theorem exp_upper_rational {a : ℝ} (ha : 0 ≤ a) {J : ℕ} (hJ : 0 < J) :
    Real.exp (-a) ≤ ((1 + a / (J : ℝ)) ^ J)⁻¹ := by
  have jpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have jnz : (J : ℝ) ≠ 0 := ne_of_gt jpos
  have hp : 1 + a / (J : ℝ) ≤ Real.exp (a / (J : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (a / (J : ℝ))
  have basepos : 0 < 1 + a / (J : ℝ) := by positivity
  have hpow := pow_le_pow_left₀ (le_of_lt basepos) hp J
  rw [← Real.exp_mul_natCast] at hpow
  have he : a / (J : ℝ) * J = a := by field_simp [jnz]
  rw [he] at hpow
  have hi := (inv_le_inv₀ (Real.exp_pos a) (pow_pos basepos J)).mpr hpow
  simpa [Real.exp_neg] using hi

theorem exp_lower_rational {b : ℝ} (hb : 0 ≤ b) {J : ℕ} (hJ : 0 < J)
    (hbJ : b ≤ (J : ℝ)) : (1 - b / (J : ℝ)) ^ J ≤ Real.exp (-b) := by
  have jpos : (0 : ℝ) < J := by exact_mod_cast hJ
  have jnz : (J : ℝ) ≠ 0 := ne_of_gt jpos
  have hp : 1 - b / (J : ℝ) ≤ Real.exp (-b / (J : ℝ)) := by
    simpa [sub_eq_add_neg, neg_div, add_comm] using Real.add_one_le_exp (-b / (J : ℝ))
  have hbase : 0 ≤ 1 - b / (J : ℝ) := by
    have : b / (J : ℝ) ≤ 1 := (div_le_one jpos).mpr hbJ
    linarith
  have hpow := pow_le_pow_left₀ hbase hp J
  rw [← Real.exp_mul_natCast] at hpow
  have he : -b / (J : ℝ) * J = -b := by field_simp [jnz]
  simpa [he] using hpow

/-- Finite exact rational bounds enclose the height CDF when survival is enclosed. -/
theorem survival_enclosure (m : ℕ) {l z u : ℝ}
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hlz : l ≤ z) (hzu : z ≤ u) :
    heightCDF m u ≤ heightCDF m z ∧ heightCDF m z ≤ heightCDF m l := by
  exact ⟨heightCDF_antitone m hz hu hzu, heightCDF_antitone m hl hz hlz⟩

end YuleAnomaly
