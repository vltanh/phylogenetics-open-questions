import CollapsedClock.Design

namespace CollapsedClock

-- The root recurrences enumerate the actual eligible pair races.
theorem many_root_initial : rootOneMany 1 = rootThree ∧ rootTwoMany 1 = rootFourA := by
  constructor <;> ext <;>
    norm_num [rootOneMany, rootTwoMany, rootThree, rootFourA]

theorem many_root_one_recurrence {k : ℝ} (hk : 1 < k) :
    pairRate (k + 2) * (rootOneMany k).ab =
      1 + pairRate k * (rootOneMany (k - 1)).ab ∧
    pairRate (k + 2) * (rootOneMany k).ac =
      k + pairRate k * (rootOneMany (k - 1)).ac := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have hp1 : k - 1 + 1 ≠ 0 := by linarith
  constructor <;> dsimp [pairRate, rootOneMany] <;>
    field_simp [hk0, hk1, hp1] <;> ring

theorem many_root_two_recurrence {k : ℝ} (hk : 1 < k) :
    pairRate (k + 3) * (rootTwoMany k).ab =
      2 + (rootOneMany k).ab + pairRate k * (rootTwoMany (k - 1)).ab ∧
    pairRate (k + 3) * (rootTwoMany k).ac =
      2 * k + (rootOneMany k).ac + pairRate k * (rootTwoMany (k - 1)).ac ∧
    pairRate (k + 3) * (rootTwoMany k).bc =
      k + (rootOneMany k).bc + pairRate k * (rootTwoMany (k - 1)).bc := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have hk2 : k + 2 ≠ 0 := by linarith
  have hp1 : k - 1 + 1 ≠ 0 := by linarith
  have hp2 : k - 1 + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [pairRate, rootOneMany, rootTwoMany] <;>
    field_simp [hk0, hk1, hk2, hp1, hp2] <;> ring

theorem many_modes_eigenfunctions {k : ℝ} (hk : 1 < k) :
    pairRate k * (modeOne (k - 1) - modeOne k) = -modeOne k ∧
    pairRate k * (modeThree (k - 1) - modeThree k) = -3 * modeThree k := by
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k + 1 ≠ 0 := by linarith
  have hk2 : k + 2 ≠ 0 := by linarith
  have hp1 : k - 1 + 1 ≠ 0 := by linarith
  have hp2 : k - 1 + 2 ≠ 0 := by linarith
  constructor <;> dsimp [pairRate, modeOne, modeThree] <;>
    field_simp [hk0, hk1, hk2, hp1, hp2] <;> ring

theorem many_mode_generator {k : ℝ} (hk : 1 < k) (c0 c1 c3 z : ℝ) :
    pairRate k * (modeMean c0 c1 c3 (k - 1) z - modeMean c0 c1 c3 k z) =
      -c1 * modeOne k * z - 3 * c3 * modeThree k * z ^ 3 := by
  obtain ⟨h1, h3⟩ := many_modes_eigenfunctions hk
  dsimp [modeMean]
  linear_combination (c1 * z) * h1 + (c3 * z ^ 3) * h3

theorem many_mode_derivative (c0 c1 c3 k t : ℝ) :
    HasDerivAt (fun s : ℝ => modeMean c0 c1 c3 k (Real.exp (-s)))
      (-c1 * modeOne k * Real.exp (-t) -
        3 * c3 * modeThree k * Real.exp (-t) ^ 3) t := by
  have he := exp_neg_derivative t
  have h1 := he.const_mul (c1 * modeOne k)
  have h3 := (he.pow 3).const_mul (c3 * modeThree k)
  convert ((hasDerivAt_const t c0).add h1).add h3 using 1 <;>
    (try funext s) <;> simp [modeMean] <;> ring

theorem many_mode_backward_equation {k : ℝ} (hk : 1 < k) (c0 c1 c3 t : ℝ) :
    HasDerivAt (fun s : ℝ => modeMean c0 c1 c3 k (Real.exp (-s)))
      (pairRate k * (modeMean c0 c1 c3 (k - 1) (Real.exp (-t)) -
        modeMean c0 c1 c3 k (Real.exp (-t)))) t := by
  rw [many_mode_generator hk]
  exact many_mode_derivative c0 c1 c3 k t

theorem many_mean_initial {k : ℝ} (hk : 0 < k) :
    manyF (modeOne k) 1 = (rootOneMany k).ac ∧
    manyMeanAC (modeOne k) (modeThree k) 1 = (rootTwoMany k).ac ∧
    manyMeanBC (modeOne k) (modeThree k) 1 = (rootTwoMany k).bc := by
  have hk1 : k + 1 ≠ 0 := by linarith
  have hk2 : k + 2 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp [manyF, manyMeanAC, manyMeanBC, rootOneMany, rootTwoMany,
      modeOne, modeThree] <;> field_simp [hk1, hk2] <;> ring

theorem many_means_as_modes (k z : ℝ) :
    manyF (modeOne k) z = modeMean (1 / 3) (1 / 6) 0 k z ∧
    manyMeanAC (modeOne k) (modeThree k) z = modeMean (7 / 18) (4 / 15) (1 / 90) k z ∧
    manyMeanBC (modeOne k) (modeThree k) z = modeMean (2 / 9) (7 / 60) (-1 / 180) k z := by
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [manyF, manyMeanAC, manyMeanBC, modeMean] <;> ring

theorem many_modes_at_one (z : ℝ) :
    manyF (modeOne 1) z = 1 / 3 ∧
    manyMeanAC (modeOne 1) (modeThree 1) z = 7 / 18 ∧
    manyMeanBC (modeOne 1) (modeThree 1) z = 2 / 9 := by
  norm_num [modeOne, modeThree, manyF, manyMeanAC, manyMeanBC]

theorem many_first_event_law (a b x y : ℝ) : manyRaw a b x y = manyLaw a b x y := by
  ext <;> dsimp [manyRaw, manyLaw, manyB, manyD, manyF, manyH, manyG,
    manyMeanAC, manyMeanBC, earlyWeight, oneRootWeight, twoRootWeight,
    hitAB, stayTwo, reachOne] <;> ring

theorem many_one_specialization (x y : ℝ) : manyOutgroup 1 x y = sister x y := by
  ext <;> dsimp [manyOutgroup, modeOne, modeThree, manyLaw,
    manyB, manyD, manyF, manyH, manyG, sister] <;> norm_num <;> ring

theorem many_parameters_nonnegative {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ modeOne q ∧ 0 ≤ modeThree q := by
  by_cases hq1 : q = 1
  · subst q
    norm_num [modeOne, modeThree]
  · have hq2 : 2 ≤ q := by omega
    have hr : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    have h1 : 0 ≤ (q : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (q : ℝ) - 2 := by linarith
    constructor <;> dsimp [modeOne, modeThree] <;> positivity

theorem many_positive {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    0 < manyF a z ∧ 0 < manyH a b z := by
  constructor <;> dsimp [manyF, manyH] <;> positivity

theorem many_f_secant_identity (a b z w : ℝ) :
    manyF a z ^ 2 * (w * manyH a b w) -
      manyF a w ^ 2 * (z * manyH a b z) =
        (w - z) * manyFSecant a b z w := by
  dsimp [manyF, manyH, manyFSecant]
  ring

theorem many_g_secant_identity (a b z w : ℝ) :
    manyG a b z * manyH a b w - manyG a b w * manyH a b z =
      (w - z) * manyGSecant a b z w := by
  dsimp [manyG, manyH, manyGSecant]
  ring

theorem many_zf_secant_identity (a z w : ℝ) :
    w * manyF a w - z * manyF a z = (w - z) * (a * w + a * z + 2) / 6 := by
  dsimp [manyF]
  ring

theorem many_secants_positive {a b z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < z) (hw : 0 < w) :
    0 < manyFSecant a b z w ∧ 0 ≤ manyGSecant a b z w := by
  constructor <;> dsimp [manyFSecant, manyGSecant] <;> positivity

-- Elementary comparison avoids invoking a local inverse theorem.
theorem positive_weighted_square_comparison {u v f g c d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hg : 0 < g)
    (hc : 0 < c) (hd : 0 < d) (heq : u ^ 2 * c = v ^ 2 * d)
    (hsec : g ^ 2 * c < f ^ 2 * d) : v * g < u * f := by
  have heq' := congrArg (fun t : ℝ => t * g ^ 2) heq
  have hp := mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hsec)
  have hid : u ^ 2 * (f ^ 2 * d - g ^ 2 * c) =
      d * ((u * f) ^ 2 - (v * g) ^ 2) := by nlinarith [heq']
  rw [hid] at hp
  have hsq : (v * g) ^ 2 < (u * f) ^ 2 :=
    sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hp)
  exact (sq_lt_sq₀ (le_of_lt (mul_pos hv hg)) (le_of_lt (mul_pos hu hf))).mp hsq

theorem many_contour_form {a b z y : ℝ} (hh : manyH a b z ≠ 0) :
    manyB a b z y = y * manyF a z - z * manyF a z / 2 +
      manyD a b z y * (manyG a b z / manyH a b z) := by
  dsimp [manyB, manyD]
  field_simp [hh]
  <;> ring

theorem many_contour_strict {a b z w y v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hw : 0 < w)
    (hy : 0 < y) (hv : 0 < v) (hzw : z < w)
    (hd : manyD a b z y = manyD a b w v) :
    manyB a b w v < manyB a b z y := by
  obtain ⟨hfz, hhz⟩ := many_positive ha hb hz
  obtain ⟨hfw, hhw⟩ := many_positive ha hb hw
  obtain ⟨hfs, hgs⟩ := many_secants_positive ha hb hz hw
  have hdiff : 0 < w - z := sub_pos.mpr hzw
  have hfsec : manyF a w ^ 2 * (z * manyH a b z) <
      manyF a z ^ 2 * (w * manyH a b w) := by
    have hp := mul_pos hdiff hfs
    linarith [many_f_secant_identity a b z w]
  have heq : y ^ 2 * (z * manyH a b z) = v ^ 2 * (w * manyH a b w) := by
    simpa only [manyD, mul_comm, mul_left_comm, mul_assoc] using hd
  have hfirst := positive_weighted_square_comparison hy hv hfz hfw
    (mul_pos hz hhz) (mul_pos hw hhw) heq hfsec
  have hratio : manyG a b w / manyH a b w ≤ manyG a b z / manyH a b z := by
    apply (div_le_div_iff₀ hhw hhz).2
    have hp := mul_nonneg (le_of_lt hdiff) hgs
    linarith [many_g_secant_identity a b z w]
  have hlast : z * manyF a z < w * manyF a w := by
    have hp : 0 < (w - z) * (a * w + a * z + 2) / 6 := by positivity
    linarith [many_zf_secant_identity a z w]
  have hdpos : 0 < manyD a b z y := by dsimp [manyD]; positivity
  have hratio' := mul_le_mul_of_nonneg_left hratio (le_of_lt hdpos)
  rw [many_contour_form (ne_of_gt hhz), many_contour_form (ne_of_gt hhw)]
  rw [← hd]
  linarith

theorem many_contour_injective {a b z w y v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hw : 0 < w)
    (hy : 0 < y) (hv : 0 < v)
    (hd : manyD a b z y = manyD a b w v)
    (hp : manyB a b z y = manyB a b w v) : z = w ∧ y = v := by
  have hzw : z = w := by
    rcases lt_trichotomy z w with h | h | h
    · have := many_contour_strict ha hb hz hw hy hv h hd
      linarith
    · exact h
    · have := many_contour_strict ha hb hw hz hv hy h hd.symm
      linarith
  subst w
  have hhh := (many_positive ha hb hz).2
  have heq : (z * manyH a b z) * y ^ 2 = (z * manyH a b z) * v ^ 2 := by
    simpa only [manyD, mul_comm, mul_left_comm, mul_assoc] using hd
  have hs := mul_left_cancel₀ (ne_of_gt (mul_pos hz hhh)) heq
  exact ⟨rfl, le_antisymm
    ((sq_le_sq₀ (le_of_lt hy) (le_of_lt hv)).mp (le_of_eq hs))
    ((sq_le_sq₀ (le_of_lt hv) (le_of_lt hy)).mp (le_of_eq hs.symm))⟩

theorem many_law_injective {a b x y x' y' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hp : manyLaw a b x y = manyLaw a b x' y') :
    x = x' ∧ y = y' := by
  have hac := congrArg Law.ac hp
  have hbc := congrArg Law.bc hp
  have hd : manyD a b (x * y) y = manyD a b (x' * y') y' := by
    dsimp [manyLaw] at hac hbc
    linarith
  have hb' : manyB a b (x * y) y = manyB a b (x' * y') y' := by
    simpa only [manyLaw] using hbc
  obtain ⟨hz, hy_eq⟩ := many_contour_injective ha hb (mul_pos hx hy) (mul_pos hx' hy')
    hy hy' hd hb'
  subst y'
  exact ⟨mul_right_cancel₀ (ne_of_gt hy) hz, rfl⟩

theorem many_outgroup_identifies {q : ℕ} (hq : 1 ≤ q) : IdentifiesTwo (manyOutgroup q) := by
  intro x y x' y' h h' hp
  obtain ⟨ha, hb⟩ := many_parameters_nonnegative hq
  exact many_law_injective ha hb h.1 h.2.2.1 h'.1 h'.2.2.1 hp

theorem many_polynomial_eval (a b d bc z : ℝ) :
    (manyInversePoly a b d bc).eval z = manyPolynomial a b d bc z := by
  simp only [manyInversePoly, manyFPoly, manyHPoly, manyGPoly,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  dsimp [manyPolynomial, manyNumerator, manyF, manyH, manyG]
  ring

theorem many_polynomial_degree (a b d bc : ℝ) :
    (manyInversePoly a b d bc).natDegree ≤ 11 := by
  unfold manyInversePoly manyFPoly manyHPoly manyGPoly
  compute_degree

theorem many_numerator_identity (a b z y : ℝ) :
    manyNumerator a b (manyD a b z y) (manyB a b z y) z =
      y * manyH a b z * manyF a z := by
  dsimp [manyNumerator, manyD, manyB]
  ring

theorem many_inverse_polynomial_identity (a b z y : ℝ) :
    manyPolynomial a b (manyD a b z y) (manyB a b z y) z = 0 := by
  rw [manyPolynomial, many_numerator_identity]
  dsimp [manyD]
  ring

theorem many_inverse_y_equation {a b d bc z : ℝ}
    (hh : manyH a b z ≠ 0) (hf : manyF a z ≠ 0) :
    manyInverseY a b d bc z * manyH a b z * manyF a z = manyNumerator a b d bc z := by
  dsimp [manyInverseY]
  field_simp [hh, hf]
  <;> ring

theorem many_inverse_recovers {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z)
    (hn : 0 < manyNumerator a b d bc z)
    (hp : manyPolynomial a b d bc z = 0) :
    0 < manyInverseY a b d bc z ∧
    manyD a b z (manyInverseY a b d bc z) = d ∧
    manyB a b z (manyInverseY a b d bc z) = bc := by
  obtain ⟨hf, hh⟩ := many_positive ha hb hz
  have hy : 0 < manyInverseY a b d bc z := by
    dsimp [manyInverseY]
    positivity
  have hnumeq := many_inverse_y_equation (d := d) (bc := bc) (ne_of_gt hh) (ne_of_gt hf)
  have hprod : (manyD a b z (manyInverseY a b d bc z) - d) *
      (manyH a b z * manyF a z ^ 2) = 0 := by
    calc
      _ = z * (manyInverseY a b d bc z * manyH a b z * manyF a z) ^ 2 -
          d * manyH a b z * manyF a z ^ 2 := by dsimp [manyD]; ring
      _ = manyPolynomial a b d bc z := by rw [hnumeq]; rfl
      _ = 0 := hp
  have hfactor : manyH a b z * manyF a z ^ 2 ≠ 0 := by positivity
  have hd : manyD a b z (manyInverseY a b d bc z) = d := by
    have := (mul_eq_zero.mp hprod).resolve_right hfactor
    linarith
  have hbprod : manyH a b z * (manyB a b z (manyInverseY a b d bc z) - bc) = 0 := by
    have hid : manyH a b z * (manyB a b z (manyInverseY a b d bc z) - bc) =
        manyInverseY a b d bc z * manyH a b z * manyF a z -
          manyNumerator a b d bc z := by
      have hdg := congrArg (fun t : ℝ => t * manyG a b z) hd
      dsimp [manyB, manyD, manyNumerator] at hdg ⊢
      nlinarith [hdg]
    rw [hid, hnumeq]
    ring
  have hbc : manyB a b z (manyInverseY a b d bc z) = bc := by
    have := (mul_eq_zero.mp hbprod).resolve_left (ne_of_gt hh)
    linarith
  exact ⟨hy, hd, hbc⟩

theorem many_forward_certificate {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : FiniteDomain x y) :
    ManyCertificate a b (manyD a b (x * y) y) (manyB a b (x * y) y) (x * y) := by
  rcases h with ⟨hx, hx1, hy, hy1⟩
  have hz : 0 < x * y := mul_pos hx hy
  obtain ⟨hf, hh⟩ := many_positive ha hb hz
  have hy2 : y ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (le_of_lt hy) hy1 2
  have hzy : x * y ≤ y := by nlinarith [mul_nonneg (le_of_lt hy) (sub_nonneg.mpr hx1)]
  have hz2 : (x * y) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (le_of_lt hz) hzy 2
  refine ⟨hz, ?_, many_inverse_polynomial_identity a b (x * y) y, ?_, ?_⟩
  · rw [many_numerator_identity]
    positivity
  · have hp := mul_le_mul_of_nonneg_left hy2 (le_of_lt (mul_pos hz hh))
    simpa only [manyD, mul_one, mul_comm, mul_left_comm, mul_assoc] using hp
  · have hp := mul_le_mul_of_nonneg_left hz2 (le_of_lt (mul_pos hz hh))
    dsimp [manyD]
    nlinarith [hp]

theorem many_certificate_inverse {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ManyCertificate a b d bc z) :
    FiniteDomain (z / manyInverseY a b d bc z) (manyInverseY a b d bc z) ∧
    manyD a b z (manyInverseY a b d bc z) = d ∧
    manyB a b z (manyInverseY a b d bc z) = bc := by
  rcases hc with ⟨hz, hn, hp, htop, hbot⟩
  obtain ⟨hy, hd, hbc⟩ := many_inverse_recovers ha hb hz hn hp
  have hh := (many_positive ha hb hz).2
  have hzh : 0 < z * manyH a b z := mul_pos hz hh
  have hy2 : manyInverseY a b d bc z ^ 2 ≤ 1 := by
    apply (mul_le_mul_iff_left₀ hzh).mp
    rw [← hd] at htop
    simpa only [manyD, mul_one, mul_comm, mul_left_comm, mul_assoc] using htop
  have hzy2 : z ^ 2 ≤ manyInverseY a b d bc z ^ 2 := by
    apply (mul_le_mul_iff_left₀ hzh).mp
    rw [← hd] at hbot
    dsimp [manyD] at hbot
    nlinarith [hbot]
  have hzy : z ≤ manyInverseY a b d bc z :=
    (sq_le_sq₀ (le_of_lt hz) (le_of_lt hy)).mp hzy2
  have hy1 : manyInverseY a b d bc z ≤ 1 :=
    (sq_le_sq₀ (le_of_lt hy) (by norm_num)).mp (by simpa using hy2)
  have hx1 : z / manyInverseY a b d bc z ≤ 1 := by
    apply (div_le_iff₀ hy).2
    simpa using hzy
  exact ⟨⟨div_pos hz hy, hx1, hy, hy1⟩, hd, hbc⟩

theorem many_certificate_iff {a b d bc : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ z : ℝ, ManyCertificate a b d bc z) ↔
    ∃ x y : ℝ, FiniteDomain x y ∧
      (manyLaw a b x y).ac - (manyLaw a b x y).bc = d ∧ (manyLaw a b x y).bc = bc := by
  constructor
  · rintro ⟨z, hc⟩
    obtain ⟨hdom, hd, hbc⟩ := many_certificate_inverse ha hb hc
    let y := manyInverseY a b d bc z
    have hy : y ≠ 0 := ne_of_gt hdom.2.2.1
    have hxy : (z / y) * y = z := div_mul_cancel₀ z hy
    refine ⟨z / y, y, hdom, ?_, ?_⟩
    · dsimp [manyLaw]
      rw [hxy]
      change manyB a b z y + manyD a b z y - manyB a b z y = d
      linarith [hd]
    · change manyB a b ((z / y) * y) y = bc
      rw [hxy]
      exact hbc
  · rintro ⟨x, y, hdom, hd, hbc⟩
    have hd' : manyD a b (x * y) y = d := by dsimp [manyLaw] at hd; linarith
    have hbc' : manyB a b (x * y) y = bc := hbc
    refine ⟨x * y, ?_⟩
    rw [← hd', ← hbc']
    exact many_forward_certificate ha hb hdom

theorem many_certificate_unique {a b d bc z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ManyCertificate a b d bc z) (hw : ManyCertificate a b d bc w) : z = w := by
  obtain ⟨hy, hd, hbc⟩ := many_inverse_recovers ha hb hz.1 hz.2.1 hz.2.2.1
  obtain ⟨hv, hd', hbc'⟩ := many_inverse_recovers ha hb hw.1 hw.2.1 hw.2.2.1
  exact (many_contour_injective ha hb hz.1 hw.1 hy hv
    (hd.trans hd'.symm) (hbc.trans hbc'.symm)).1

theorem many_outgroup_time_injective {q : ℕ} (hq : 1 ≤ q)
    {t3 t2 s3 s2 : ℝ}
    (hp : manyOutgroup q (Real.exp (-t3)) (Real.exp (-t2)) =
      manyOutgroup q (Real.exp (-s3)) (Real.exp (-s2))) : t3 = s3 ∧ t2 = s2 := by
  obtain ⟨ha, hb⟩ := many_parameters_nonnegative hq
  obtain ⟨h3, h2⟩ := many_law_injective ha hb (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) (Real.exp_pos _) hp
  constructor
  · have := Real.exp_injective h3
    linarith
  · have := Real.exp_injective h2
    linarith

theorem many_swapped_identifies {q : ℕ} (hq : 1 ≤ q) :
    IdentifiesTwo (fun x y => swapSisters (manyOutgroup q x y)) := by
  intro x y x' y' h h' hp
  have hh := congrArg swapSisters hp
  rw [swap_involution, swap_involution] at hh
  exact many_outgroup_identifies hq h h' hh

theorem many_certificate_z_le_one {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ManyCertificate a b d bc z) : z ≤ 1 := by
  obtain ⟨hdom, _, _⟩ := many_certificate_inverse ha hb hc
  have hy := hdom.2.2.1
  calc
    z = (z / manyInverseY a b d bc z) * manyInverseY a b d bc z :=
      (div_mul_cancel₀ z (ne_of_gt hy)).symm
    _ ≤ 1 * manyInverseY a b d bc z :=
      mul_le_mul_of_nonneg_right hdom.2.1 (le_of_lt hy)
    _ ≤ 1 := by simpa using hdom.2.2.2

theorem many_polynomial_one_degree (d bc : ℝ) :
    (manyInversePoly (modeOne 1) (modeThree 1) d bc).natDegree ≤ 3 := by
  norm_num [modeOne, modeThree, manyInversePoly, manyFPoly, manyHPoly, manyGPoly]
  compute_degree

theorem many_polynomial_two_degree (d bc : ℝ) :
    (manyInversePoly (modeOne 2) (modeThree 2) d bc).natDegree ≤ 7 := by
  norm_num [modeOne, modeThree, manyInversePoly, manyFPoly, manyHPoly, manyGPoly]
  compute_degree

end CollapsedClock
