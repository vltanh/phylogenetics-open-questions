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


end CollapsedClockChallenge
