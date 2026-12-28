import CollapsedClock.Main

namespace CollapsedClockChallenge

open CollapsedClock

theorem root_race_values :
    rootFourA = ⟨7 / 18, 7 / 18, 2 / 9⟩ ∧
    rootFourC = ⟨2 / 9, 7 / 18, 7 / 18⟩ := by
  exact @CollapsedClock.root_race_values

theorem internal_mass (y : ℝ) : stayTwo y + reachOne y + hitAB y = 1 := by
  exact @CollapsedClock.internal_mass y

theorem internal_nonnegative {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ stayTwo y ∧ 0 ≤ reachOne y ∧ 0 ≤ hitAB y := by
  exact @CollapsedClock.internal_nonnegative y hy hy1

theorem internal_semigroup (a b : ℝ) :
    stayTwo (a * b) = stayTwo a * stayTwo b ∧
    reachOne (a * b) = stayTwo a * reachOne b + reachOne a * b := by
  exact @CollapsedClock.internal_semigroup a b

theorem internal_initial : stayTwo 1 = 1 ∧ reachOne 1 = 0 ∧ hitAB 1 = 0 := by
  exact @CollapsedClock.internal_initial

theorem stayTwo_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => stayTwo (Real.exp (-s)))
      (-3 * stayTwo (Real.exp (-t))) t := by
  exact @CollapsedClock.stayTwo_derivative t

theorem reachOne_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => reachOne (Real.exp (-s)))
      (stayTwo (Real.exp (-t)) - reachOne (Real.exp (-t))) t := by
  exact @CollapsedClock.reachOne_derivative t

theorem root_weights_sum (x y : ℝ) :
    earlyWeight x y + oneRootWeight x y + twoRootWeight x y = 1 := by
  exact @CollapsedClock.root_weights_sum x y

theorem first_event_law (x y : ℝ) : rawSister x y = sister x y := by
  exact @CollapsedClock.first_event_law x y

theorem first_event_outgroup_law (x y : ℝ) : rawOutgroup x y = outgroup x y := by
  exact @CollapsedClock.first_event_outgroup_law x y

theorem sister_isLaw {x y : ℝ} (h : FiniteDomain x y) : IsLaw (sister x y) := by
  exact @CollapsedClock.sister_isLaw x y h

theorem law_coordinates (x y : ℝ) :
    uCoord (sister x y) = uParam x y ∧
    vCoord (sister x y) = vParam x y := by
  exact @CollapsedClock.law_coordinates x y

theorem law_from_coordinates (x y : ℝ) :
    sister x y = uvLaw (uParam x y) (vParam x y) := by
  exact @CollapsedClock.law_from_coordinates x y

theorem reconstruct_normalized_law {p : Law} (h : p.ab + p.ac + p.bc = 1) :
    uvLaw (uCoord p) (vCoord p) = p := by
  exact @CollapsedClock.reconstruct_normalized_law p h

theorem modal_gaps (x y : ℝ) :
    (sister x y).ab - (sister x y).ac =
      (2 - uParam x y - vParam x y) / 2 ∧
    (sister x y).ac - (sister x y).bc = vParam x y / 6 := by
  exact @CollapsedClock.modal_gaps x y

theorem cubic_identity (x y : ℝ) : cubic (uParam x y) (vParam x y) y = 0 := by
  exact @CollapsedClock.cubic_identity x y

theorem cubic_difference (u v y z : ℝ) :
    cubic u v z - cubic u v y = (z - y) * secantFactor u y z := by
  exact @CollapsedClock.cubic_difference u v y z

theorem secant_lower_bound {u y z : ℝ} (hu : 0 ≤ u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) :
    u ^ 2 / 2 ≤ secantFactor u y z := by
  exact @CollapsedClock.secant_lower_bound u y z hu hy hz

theorem cubic_strict_mono {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) (hyz : y < z) :
    cubic u v y < cubic u v z := by
  exact @CollapsedClock.cubic_strict_mono u v y z hu hy hz hyz

theorem cubic_unique {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z)
    (hfy : cubic u v y = 0) (hfz : cubic u v z = 0) : y = z := by
  exact @CollapsedClock.cubic_unique u v y z hu hy hz hfy hfz

theorem image_bounds {x y : ℝ} (h : FiniteDomain x y) :
    Feasible (uParam x y) (vParam x y) := by
  exact @CollapsedClock.image_bounds x y h

theorem interior_image_bounds {x y : ℝ} (h : Interior x y) :
    StrictFeasible (uParam x y) (vParam x y) := by
  exact @CollapsedClock.interior_image_bounds x y h

theorem root_in_bracket {x y : ℝ} (h : FiniteDomain x y) :
    lowerEndpoint (uParam x y) < y ∧ y ≤ upperEndpoint (uParam x y) := by
  exact @CollapsedClock.root_in_bracket x y h

theorem feasible_bracket {u v : ℝ} (h : Feasible u v) :
    lowerEndpoint u < upperEndpoint u ∧
    cubic u v (lowerEndpoint u) < 0 ∧
    0 ≤ cubic u v (upperEndpoint u) := by
  exact @CollapsedClock.feasible_bracket u v h

theorem feasible_root_exists {u v : ℝ} (h : Feasible u v) :
    ∃ y : ℝ, lowerEndpoint u < y ∧ y ≤ upperEndpoint u ∧ cubic u v y = 0 := by
  exact @CollapsedClock.feasible_root_exists u v h

theorem inverse_from_root {u v y : ℝ} (hu : 0 < u)
    (hly : lowerEndpoint u < y) (hyu : y ≤ upperEndpoint u)
    (hfy : cubic u v y = 0) :
    FiniteDomain (inverseX u y) y ∧
    uParam (inverseX u y) y = u ∧ vParam (inverseX u y) y = v := by
  exact @CollapsedClock.inverse_from_root u v y hu hly hyu hfy

theorem feasible_iff {u v : ℝ} :
    Feasible u v ↔ ∃ x y : ℝ, FiniteDomain x y ∧ uParam x y = u ∧ vParam x y = v := by
  exact @CollapsedClock.feasible_iff u v

theorem strict_feasible_iff {u v : ℝ} :
    StrictFeasible u v ↔ ∃ x y : ℝ, Interior x y ∧ uParam x y = u ∧ vParam x y = v := by
  exact @CollapsedClock.strict_feasible_iff u v

theorem parameter_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hu : uParam x y = uParam x' y') (hv : vParam x y = vParam x' y') :
    x = x' ∧ y = y' := by
  exact @CollapsedClock.parameter_injective x y x' y' h h' hu hv

theorem collapsed_law_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hp : rawSister x y = rawSister x' y') : x = x' ∧ y = y' := by
  exact @CollapsedClock.collapsed_law_injective x y x' y' h h' hp

theorem finite_time_domain {t3 t2 : ℝ} (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) :
    FiniteDomain (Real.exp (-t3)) (Real.exp (-t2)) := by
  exact @CollapsedClock.finite_time_domain t3 t2 ht3 ht2

theorem time_injective {t3 t2 s3 s2 : ℝ}
    (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) (hs3 : 0 ≤ s3) (hs2 : 0 ≤ s2)
    (hp : rawSister (Real.exp (-t3)) (Real.exp (-t2)) =
      rawSister (Real.exp (-s3)) (Real.exp (-s2))) : t3 = s3 ∧ t2 = s2 := by
  exact @CollapsedClock.time_injective t3 t2 s3 s2 ht3 ht2 hs3 hs2 hp

theorem logarithmic_recovery {x y : ℝ} (h : FiniteDomain x y) :
    0 ≤ -Real.log x ∧ 0 ≤ -Real.log y ∧
    Real.exp (-(-Real.log x)) = x ∧ Real.exp (-(-Real.log y)) = y := by
  exact @CollapsedClock.logarithmic_recovery x y h

theorem strict_modal_order {x y : ℝ} (h : Interior x y) :
    (sister x y).bc < (sister x y).ac ∧ (sister x y).ac < (sister x y).ab := by
  exact @CollapsedClock.strict_modal_order x y h

theorem outgroup_scalar_law (x y : ℝ) :
    outgroup x y = ⟨1 - outgroupCoord x y / 9,
      outgroupCoord x y / 18, outgroupCoord x y / 18⟩ := by
  exact @CollapsedClock.outgroup_scalar_law x y

theorem outgroup_fibre_iff {w y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Interior (outgroupX w y) y ↔ outgroupFibre w y := by
  exact @CollapsedClock.outgroup_fibre_iff w y hy0 hy1

theorem outgroup_fibre_exact {w y : ℝ} (hy0 : 0 < y) :
    outgroupCoord (outgroupX w y) y = w ∧
    ∀ x : ℝ, outgroupCoord x y = w → x = outgroupX w y := by
  exact @CollapsedClock.outgroup_fibre_exact w y hy0

theorem outgroup_positive_fibre {x y w : ℝ} :
    (Interior x y ∧ outgroupCoord x y = w) ↔
    (outgroupFibre w y ∧ x = outgroupX w y) := by
  exact @CollapsedClock.outgroup_positive_fibre x y w

theorem outgroup_fibre_open (w : ℝ) : IsOpen {y : ℝ | outgroupFibre w y} := by
  exact @CollapsedClock.outgroup_fibre_open w

theorem outgroup_interval_fibre {x y : ℝ} (h : Interior x y) :
    ∃ l r : ℝ, l < y ∧ y < r ∧ ∀ z : ℝ, l < z → z < r →
      Interior (outgroupX (outgroupCoord x y) z) z ∧
      outgroup (outgroupX (outgroupCoord x y) z) z = outgroup x y := by
  exact @CollapsedClock.outgroup_interval_fibre x y h

theorem outgroup_ambiguity :
    Interior (1 / 2 : ℝ) (1 / 2) ∧
    Interior (1850 / 2401 : ℝ) (49 / 100) ∧
    outgroup (1 / 2) (1 / 2) = outgroup (1850 / 2401) (49 / 100) ∧
    (1 / 2 : ℝ) ≠ 1850 / 2401 := by
  exact @CollapsedClock.outgroup_ambiguity

theorem sister_identifies : IdentifiesTwo sister := by
  exact @CollapsedClock.sister_identifies

theorem swap_involution (p : Law) : swapSisters (swapSisters p) = p := by
  exact @CollapsedClock.swap_involution p

theorem other_sister_identifies :
    IdentifiesTwo (fun x y => swapSisters (sister x y)) := by
  exact @CollapsedClock.other_sister_identifies

theorem outgroup_not_identifies : ¬IdentifiesTwo outgroup := by
  exact @CollapsedClock.outgroup_not_identifies

theorem single_not_identifies : ¬IdentifiesTwo (fun (_ : ℝ) y => single y) := by
  exact @CollapsedClock.single_not_identifies

theorem small_allocations {r s q : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq : 1 ≤ q) (hn : r + s + q ≤ 4) :
    (r = 1 ∧ s = 1 ∧ q = 1) ∨ (r = 2 ∧ s = 1 ∧ q = 1) ∨
    (r = 1 ∧ s = 2 ∧ q = 1) ∨ (r = 1 ∧ s = 1 ∧ q = 2) := by
  exact @CollapsedClock.small_allocations r s q hr hs hq hn

theorem minimum_sampling_classification {r s q : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hq : 1 ≤ q) (hn : r + s + q ≤ 4) :
    IdentifiesTwo (allocationLaw r s q) ↔ r ≠ s := by
  exact @CollapsedClock.minimum_sampling_classification r s q hr hs hq hn

theorem residual_certificate {u v y z : ℝ} (hu : 0 ≤ u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) (hfy : cubic u v y = 0) :
    |z - y| * u ^ 2 ≤ 2 * |cubic u v z| := by
  exact @CollapsedClock.residual_certificate u v y z hu hy hz hfy

theorem bracket_step_width (u v l r : ℝ) :
    (bracketStep u v (l, r)).2 - (bracketStep u v (l, r)).1 = (r - l) / 2 := by
  exact @CollapsedClock.bracket_step_width u v l r

theorem bracket_step_sound {u v l r y : ℝ} (hu : 0 < u)
    (hl : u / 2 ≤ l) (hly : l ≤ y) (hyr : y ≤ r) (hfy : cubic u v y = 0) :
    (bracketStep u v (l, r)).1 ≤ y ∧ y ≤ (bracketStep u v (l, r)).2 ∧
    u / 2 ≤ (bracketStep u v (l, r)).1 := by
  exact @CollapsedClock.bracket_step_sound u v l r y hu hl hly hyr hfy

theorem brackets_width (u v : ℝ) (k : ℕ) :
    (brackets u v k).2 - (brackets u v k).1 =
      (upperEndpoint u - lowerEndpoint u) / (2 : ℝ) ^ k := by
  exact @CollapsedClock.brackets_width u v k

theorem brackets_contain_root {u v y : ℝ} (hu : 0 < u)
    (hly : lowerEndpoint u ≤ y) (hyu : y ≤ upperEndpoint u)
    (hfy : cubic u v y = 0) (k : ℕ) :
    (brackets u v k).1 ≤ y ∧ y ≤ (brackets u v k).2 ∧
    u / 2 ≤ (brackets u v k).1 := by
  exact @CollapsedClock.brackets_contain_root u v y hu hly hyu hfy k

theorem inverse_parameter_enclosure {u l y r : ℝ} (hu : 0 ≤ u)
    (hl0 : 0 < l) (hly : l ≤ y) (hyr : y ≤ r) :
    inverseX u l ≤ inverseX u y ∧ inverseX u y ≤ inverseX u r := by
  exact @CollapsedClock.inverse_parameter_enclosure u l y r hu hl0 hly hyr

theorem ac_derivative_x (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister z y).ac) (-y / 6 + 2 * y ^ 3 / 9) x := by
  exact @CollapsedClock.ac_derivative_x x y

theorem bc_derivative_x (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister z y).bc) (-y / 6 + y ^ 3 / 18) x := by
  exact @CollapsedClock.bc_derivative_x x y

theorem ac_derivative_y (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister x z).ac) ((2 - x) / 6 + 2 * x * y ^ 2 / 3) y := by
  exact @CollapsedClock.ac_derivative_y x y

theorem bc_derivative_y (x y : ℝ) :
    HasDerivAt (fun z : ℝ => (sister x z).bc) ((2 - x) / 6 + x * y ^ 2 / 6) y := by
  exact @CollapsedClock.bc_derivative_y x y

theorem time_ac_derivative_t3 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-s)) (Real.exp (-t2))).ac)
      ((-Real.exp (-t3)) * (-Real.exp (-t2) / 6 + 2 * Real.exp (-t2) ^ 3 / 9)) t3 := by
  exact @CollapsedClock.time_ac_derivative_t3 t3 t2

theorem time_bc_derivative_t3 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-s)) (Real.exp (-t2))).bc)
      ((-Real.exp (-t3)) * (-Real.exp (-t2) / 6 + Real.exp (-t2) ^ 3 / 18)) t3 := by
  exact @CollapsedClock.time_bc_derivative_t3 t3 t2

theorem time_ac_derivative_t2 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-t3)) (Real.exp (-s))).ac)
      ((-Real.exp (-t2)) * ((2 - Real.exp (-t3)) / 6 +
        2 * Real.exp (-t3) * Real.exp (-t2) ^ 2 / 3)) t2 := by
  exact @CollapsedClock.time_ac_derivative_t2 t3 t2

theorem time_bc_derivative_t2 (t3 t2 : ℝ) :
    HasDerivAt (fun s : ℝ => (sister (Real.exp (-t3)) (Real.exp (-s))).bc)
      ((-Real.exp (-t2)) * ((2 - Real.exp (-t3)) / 6 +
        Real.exp (-t3) * Real.exp (-t2) ^ 2 / 6)) t2 := by
  exact @CollapsedClock.time_bc_derivative_t2 t3 t2

theorem jacobian_formula (x y : ℝ) :
    probabilityJacobian x y = (1 + x) * y ^ 3 / 18 ∧
    timeJacobian x y = x * (1 + x) * y ^ 4 / 18 := by
  exact @CollapsedClock.jacobian_formula x y

theorem jacobian_positive {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < probabilityJacobian x y ∧ 0 < timeJacobian x y := by
  exact @CollapsedClock.jacobian_positive x y hx hy

theorem many_root_initial : rootOneMany 1 = rootThree ∧ rootTwoMany 1 = rootFourA := by
  exact @CollapsedClock.many_root_initial

theorem many_root_one_recurrence {k : ℝ} (hk : 1 < k) :
    pairRate (k + 2) * (rootOneMany k).ab =
      1 + pairRate k * (rootOneMany (k - 1)).ab ∧
    pairRate (k + 2) * (rootOneMany k).ac =
      k + pairRate k * (rootOneMany (k - 1)).ac := by
  exact @CollapsedClock.many_root_one_recurrence k hk

theorem many_root_two_recurrence {k : ℝ} (hk : 1 < k) :
    pairRate (k + 3) * (rootTwoMany k).ab =
      2 + (rootOneMany k).ab + pairRate k * (rootTwoMany (k - 1)).ab ∧
    pairRate (k + 3) * (rootTwoMany k).ac =
      2 * k + (rootOneMany k).ac + pairRate k * (rootTwoMany (k - 1)).ac ∧
    pairRate (k + 3) * (rootTwoMany k).bc =
      k + (rootOneMany k).bc + pairRate k * (rootTwoMany (k - 1)).bc := by
  exact @CollapsedClock.many_root_two_recurrence k hk

theorem many_modes_eigenfunctions {k : ℝ} (hk : 1 < k) :
    pairRate k * (modeOne (k - 1) - modeOne k) = -modeOne k ∧
    pairRate k * (modeThree (k - 1) - modeThree k) = -3 * modeThree k := by
  exact @CollapsedClock.many_modes_eigenfunctions k hk

theorem many_mode_generator {k : ℝ} (hk : 1 < k) (c0 c1 c3 z : ℝ) :
    pairRate k * (modeMean c0 c1 c3 (k - 1) z - modeMean c0 c1 c3 k z) =
      -c1 * modeOne k * z - 3 * c3 * modeThree k * z ^ 3 := by
  exact @CollapsedClock.many_mode_generator k hk c0 c1 c3 z

theorem many_mode_derivative (c0 c1 c3 k t : ℝ) :
    HasDerivAt (fun s : ℝ => modeMean c0 c1 c3 k (Real.exp (-s)))
      (-c1 * modeOne k * Real.exp (-t) -
        3 * c3 * modeThree k * Real.exp (-t) ^ 3) t := by
  exact @CollapsedClock.many_mode_derivative c0 c1 c3 k t

theorem many_mode_backward_equation {k : ℝ} (hk : 1 < k) (c0 c1 c3 t : ℝ) :
    HasDerivAt (fun s : ℝ => modeMean c0 c1 c3 k (Real.exp (-s)))
      (pairRate k * (modeMean c0 c1 c3 (k - 1) (Real.exp (-t)) -
        modeMean c0 c1 c3 k (Real.exp (-t)))) t := by
  exact @CollapsedClock.many_mode_backward_equation k hk c0 c1 c3 t

theorem many_mean_initial {k : ℝ} (hk : 0 < k) :
    manyF (modeOne k) 1 = (rootOneMany k).ac ∧
    manyMeanAC (modeOne k) (modeThree k) 1 = (rootTwoMany k).ac ∧
    manyMeanBC (modeOne k) (modeThree k) 1 = (rootTwoMany k).bc := by
  exact @CollapsedClock.many_mean_initial k hk

theorem many_means_as_modes (k z : ℝ) :
    manyF (modeOne k) z = modeMean (1 / 3) (1 / 6) 0 k z ∧
    manyMeanAC (modeOne k) (modeThree k) z = modeMean (7 / 18) (4 / 15) (1 / 90) k z ∧
    manyMeanBC (modeOne k) (modeThree k) z = modeMean (2 / 9) (7 / 60) (-1 / 180) k z := by
  exact @CollapsedClock.many_means_as_modes k z

theorem many_modes_at_one (z : ℝ) :
    manyF (modeOne 1) z = 1 / 3 ∧
    manyMeanAC (modeOne 1) (modeThree 1) z = 7 / 18 ∧
    manyMeanBC (modeOne 1) (modeThree 1) z = 2 / 9 := by
  exact @CollapsedClock.many_modes_at_one z

theorem many_first_event_law (a b x y : ℝ) : manyRaw a b x y = manyLaw a b x y := by
  exact @CollapsedClock.many_first_event_law a b x y

theorem many_one_specialization (x y : ℝ) : manyOutgroup 1 x y = sister x y := by
  exact @CollapsedClock.many_one_specialization x y

theorem many_parameters_nonnegative {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ modeOne q ∧ 0 ≤ modeThree q := by
  exact @CollapsedClock.many_parameters_nonnegative q hq

theorem many_positive {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) :
    0 < manyF a z ∧ 0 < manyH a b z := by
  exact @CollapsedClock.many_positive a b z ha hb hz

theorem many_f_secant_identity (a b z w : ℝ) :
    manyF a z ^ 2 * (w * manyH a b w) -
      manyF a w ^ 2 * (z * manyH a b z) =
        (w - z) * manyFSecant a b z w := by
  exact @CollapsedClock.many_f_secant_identity a b z w

theorem many_g_secant_identity (a b z w : ℝ) :
    manyG a b z * manyH a b w - manyG a b w * manyH a b z =
      (w - z) * manyGSecant a b z w := by
  exact @CollapsedClock.many_g_secant_identity a b z w

theorem many_zf_secant_identity (a z w : ℝ) :
    w * manyF a w - z * manyF a z = (w - z) * (a * w + a * z + 2) / 6 := by
  exact @CollapsedClock.many_zf_secant_identity a z w

theorem many_secants_positive {a b z w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : 0 < z) (hw : 0 < w) :
    0 < manyFSecant a b z w ∧ 0 ≤ manyGSecant a b z w := by
  exact @CollapsedClock.many_secants_positive a b z w ha hb hz hw

theorem positive_weighted_square_comparison {u v f g c d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hg : 0 < g)
    (hc : 0 < c) (hd : 0 < d) (heq : u ^ 2 * c = v ^ 2 * d)
    (hsec : g ^ 2 * c < f ^ 2 * d) : v * g < u * f := by
  exact @CollapsedClock.positive_weighted_square_comparison u v f g c d hu hv hf hg hc hd heq hsec

theorem many_contour_form {a b z y : ℝ} (hh : manyH a b z ≠ 0) :
    manyB a b z y = y * manyF a z - z * manyF a z / 2 +
      manyD a b z y * (manyG a b z / manyH a b z) := by
  exact @CollapsedClock.many_contour_form a b z y hh

theorem many_contour_strict {a b z w y v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hw : 0 < w)
    (hy : 0 < y) (hv : 0 < v) (hzw : z < w)
    (hd : manyD a b z y = manyD a b w v) :
    manyB a b w v < manyB a b z y := by
  exact @CollapsedClock.many_contour_strict a b z w y v ha hb hz hw hy hv hzw hd

theorem many_contour_injective {a b z w y v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z) (hw : 0 < w)
    (hy : 0 < y) (hv : 0 < v)
    (hd : manyD a b z y = manyD a b w v)
    (hp : manyB a b z y = manyB a b w v) : z = w ∧ y = v := by
  exact @CollapsedClock.many_contour_injective a b z w y v ha hb hz hw hy hv hd hp

theorem many_law_injective {a b x y x' y' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hp : manyLaw a b x y = manyLaw a b x' y') :
    x = x' ∧ y = y' := by
  exact @CollapsedClock.many_law_injective a b x y x' y' ha hb hx hy hx' hy' hp

theorem many_outgroup_identifies {q : ℕ} (hq : 1 ≤ q) : IdentifiesTwo (manyOutgroup q) := by
  exact @CollapsedClock.many_outgroup_identifies q hq

theorem many_polynomial_eval (a b d bc z : ℝ) :
    (manyInversePoly a b d bc).eval z = manyPolynomial a b d bc z := by
  exact @CollapsedClock.many_polynomial_eval a b d bc z

theorem many_polynomial_degree (a b d bc : ℝ) :
    (manyInversePoly a b d bc).natDegree ≤ 11 := by
  exact @CollapsedClock.many_polynomial_degree a b d bc

theorem many_numerator_identity (a b z y : ℝ) :
    manyNumerator a b (manyD a b z y) (manyB a b z y) z =
      y * manyH a b z * manyF a z := by
  exact @CollapsedClock.many_numerator_identity a b z y

theorem many_inverse_polynomial_identity (a b z y : ℝ) :
    manyPolynomial a b (manyD a b z y) (manyB a b z y) z = 0 := by
  exact @CollapsedClock.many_inverse_polynomial_identity a b z y

theorem many_inverse_y_equation {a b d bc z : ℝ}
    (hh : manyH a b z ≠ 0) (hf : manyF a z ≠ 0) :
    manyInverseY a b d bc z * manyH a b z * manyF a z = manyNumerator a b d bc z := by
  exact @CollapsedClock.many_inverse_y_equation a b d bc z hh hf

theorem many_inverse_recovers {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 < z)
    (hn : 0 < manyNumerator a b d bc z)
    (hp : manyPolynomial a b d bc z = 0) :
    0 < manyInverseY a b d bc z ∧
    manyD a b z (manyInverseY a b d bc z) = d ∧
    manyB a b z (manyInverseY a b d bc z) = bc := by
  exact @CollapsedClock.many_inverse_recovers a b d bc z ha hb hz hn hp

theorem many_forward_certificate {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : FiniteDomain x y) :
    ManyCertificate a b (manyD a b (x * y) y) (manyB a b (x * y) y) (x * y) := by
  exact @CollapsedClock.many_forward_certificate a b x y ha hb h

theorem many_certificate_inverse {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ManyCertificate a b d bc z) :
    FiniteDomain (z / manyInverseY a b d bc z) (manyInverseY a b d bc z) ∧
    manyD a b z (manyInverseY a b d bc z) = d ∧
    manyB a b z (manyInverseY a b d bc z) = bc := by
  exact @CollapsedClock.many_certificate_inverse a b d bc z ha hb hc

theorem many_certificate_iff {a b d bc : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ z : ℝ, ManyCertificate a b d bc z) ↔
    ∃ x y : ℝ, FiniteDomain x y ∧
      (manyLaw a b x y).ac - (manyLaw a b x y).bc = d ∧ (manyLaw a b x y).bc = bc := by
  exact @CollapsedClock.many_certificate_iff a b d bc ha hb

theorem many_certificate_unique {a b d bc z w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : ManyCertificate a b d bc z) (hw : ManyCertificate a b d bc w) : z = w := by
  exact @CollapsedClock.many_certificate_unique a b d bc z w ha hb hz hw

theorem many_outgroup_time_injective {q : ℕ} (hq : 1 ≤ q)
    {t3 t2 s3 s2 : ℝ}
    (hp : manyOutgroup q (Real.exp (-t3)) (Real.exp (-t2)) =
      manyOutgroup q (Real.exp (-s3)) (Real.exp (-s2))) : t3 = s3 ∧ t2 = s2 := by
  exact @CollapsedClock.many_outgroup_time_injective q hq t3 t2 s3 s2 hp

theorem many_swapped_identifies {q : ℕ} (hq : 1 ≤ q) :
    IdentifiesTwo (fun x y => swapSisters (manyOutgroup q x y)) := by
  exact @CollapsedClock.many_swapped_identifies q hq

theorem many_certificate_z_le_one {a b d bc z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : ManyCertificate a b d bc z) : z ≤ 1 := by
  exact @CollapsedClock.many_certificate_z_le_one a b d bc z ha hb hc

theorem many_polynomial_one_degree (d bc : ℝ) :
    (manyInversePoly (modeOne 1) (modeThree 1) d bc).natDegree ≤ 3 := by
  exact @CollapsedClock.many_polynomial_one_degree d bc

theorem many_polynomial_two_degree (d bc : ℝ) :
    (manyInversePoly (modeOne 2) (modeThree 2) d bc).natDegree ≤ 7 := by
  exact @CollapsedClock.many_polynomial_two_degree d bc


end CollapsedClockChallenge
