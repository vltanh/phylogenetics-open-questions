import CollapsedTopology.Main

namespace CollapsedTopologyChallenge

open CollapsedTopology

theorem root_race_values :
    rootFourA = ⟨7 / 18, 7 / 18, 2 / 9⟩ ∧
    rootFourC = ⟨2 / 9, 7 / 18, 7 / 18⟩ := by
  exact @CollapsedTopology.root_race_values

theorem internal_mass (y : ℝ) : stayTwo y + reachOne y + hitAB y = 1 := by
  exact @CollapsedTopology.internal_mass y

theorem internal_nonnegative {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ stayTwo y ∧ 0 ≤ reachOne y ∧ 0 ≤ hitAB y := by
  exact @CollapsedTopology.internal_nonnegative y hy hy1

theorem internal_semigroup (a b : ℝ) :
    stayTwo (a * b) = stayTwo a * stayTwo b ∧
    reachOne (a * b) = stayTwo a * reachOne b + reachOne a * b := by
  exact @CollapsedTopology.internal_semigroup a b

theorem internal_initial : stayTwo 1 = 1 ∧ reachOne 1 = 0 ∧ hitAB 1 = 0 := by
  exact @CollapsedTopology.internal_initial

theorem stayTwo_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => stayTwo (Real.exp (-s)))
      (-3 * stayTwo (Real.exp (-t))) t := by
  exact @CollapsedTopology.stayTwo_derivative t

theorem reachOne_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => reachOne (Real.exp (-s)))
      (stayTwo (Real.exp (-t)) - reachOne (Real.exp (-t))) t := by
  exact @CollapsedTopology.reachOne_derivative t

theorem root_weights_sum (x y : ℝ) :
    earlyWeight x y + oneRootWeight x y + twoRootWeight x y = 1 := by
  exact @CollapsedTopology.root_weights_sum x y

theorem first_event_law (x y : ℝ) : rawSister x y = sister x y := by
  exact @CollapsedTopology.first_event_law x y

theorem first_event_outgroup_law (x y : ℝ) : rawOutgroup x y = outgroup x y := by
  exact @CollapsedTopology.first_event_outgroup_law x y

theorem sister_isLaw {x y : ℝ} (h : FiniteDomain x y) : IsLaw (sister x y) := by
  exact @CollapsedTopology.sister_isLaw x y h

theorem law_coordinates (x y : ℝ) :
    uCoord (sister x y) = uParam x y ∧
    vCoord (sister x y) = vParam x y := by
  exact @CollapsedTopology.law_coordinates x y

theorem law_from_coordinates (x y : ℝ) :
    sister x y = uvLaw (uParam x y) (vParam x y) := by
  exact @CollapsedTopology.law_from_coordinates x y

theorem reconstruct_normalized_law {p : Law} (h : p.ab + p.ac + p.bc = 1) :
    uvLaw (uCoord p) (vCoord p) = p := by
  exact @CollapsedTopology.reconstruct_normalized_law p h

theorem modal_gaps (x y : ℝ) :
    (sister x y).ab - (sister x y).ac =
      (2 - uParam x y - vParam x y) / 2 ∧
    (sister x y).ac - (sister x y).bc = vParam x y / 6 := by
  exact @CollapsedTopology.modal_gaps x y

theorem cubic_identity (x y : ℝ) : cubic (uParam x y) (vParam x y) y = 0 := by
  exact @CollapsedTopology.cubic_identity x y

theorem cubic_difference (u v y z : ℝ) :
    cubic u v z - cubic u v y = (z - y) * secantFactor u y z := by
  exact @CollapsedTopology.cubic_difference u v y z

theorem secant_lower_bound {u y z : ℝ} (hu : 0 ≤ u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) :
    u ^ 2 / 2 ≤ secantFactor u y z := by
  exact @CollapsedTopology.secant_lower_bound u y z hu hy hz

theorem cubic_strict_mono {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) (hyz : y < z) :
    cubic u v y < cubic u v z := by
  exact @CollapsedTopology.cubic_strict_mono u v y z hu hy hz hyz

theorem cubic_unique {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z)
    (hfy : cubic u v y = 0) (hfz : cubic u v z = 0) : y = z := by
  exact @CollapsedTopology.cubic_unique u v y z hu hy hz hfy hfz

theorem image_bounds {x y : ℝ} (h : FiniteDomain x y) :
    Feasible (uParam x y) (vParam x y) := by
  exact @CollapsedTopology.image_bounds x y h

theorem interior_image_bounds {x y : ℝ} (h : Interior x y) :
    StrictFeasible (uParam x y) (vParam x y) := by
  exact @CollapsedTopology.interior_image_bounds x y h

theorem root_in_bracket {x y : ℝ} (h : FiniteDomain x y) :
    lowerEndpoint (uParam x y) < y ∧ y ≤ upperEndpoint (uParam x y) := by
  exact @CollapsedTopology.root_in_bracket x y h

theorem feasible_bracket {u v : ℝ} (h : Feasible u v) :
    lowerEndpoint u < upperEndpoint u ∧
    cubic u v (lowerEndpoint u) < 0 ∧
    0 ≤ cubic u v (upperEndpoint u) := by
  exact @CollapsedTopology.feasible_bracket u v h

theorem feasible_root_exists {u v : ℝ} (h : Feasible u v) :
    ∃ y : ℝ, lowerEndpoint u < y ∧ y ≤ upperEndpoint u ∧ cubic u v y = 0 := by
  exact @CollapsedTopology.feasible_root_exists u v h

theorem inverse_from_root {u v y : ℝ} (hu : 0 < u)
    (hly : lowerEndpoint u < y) (hyu : y ≤ upperEndpoint u)
    (hfy : cubic u v y = 0) :
    FiniteDomain (inverseX u y) y ∧
    uParam (inverseX u y) y = u ∧ vParam (inverseX u y) y = v := by
  exact @CollapsedTopology.inverse_from_root u v y hu hly hyu hfy

theorem feasible_iff {u v : ℝ} :
    Feasible u v ↔ ∃ x y : ℝ, FiniteDomain x y ∧ uParam x y = u ∧ vParam x y = v := by
  exact @CollapsedTopology.feasible_iff u v

theorem strict_feasible_iff {u v : ℝ} :
    StrictFeasible u v ↔ ∃ x y : ℝ, Interior x y ∧ uParam x y = u ∧ vParam x y = v := by
  exact @CollapsedTopology.strict_feasible_iff u v

theorem parameter_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hu : uParam x y = uParam x' y') (hv : vParam x y = vParam x' y') :
    x = x' ∧ y = y' := by
  exact @CollapsedTopology.parameter_injective x y x' y' h h' hu hv

theorem collapsed_law_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hp : rawSister x y = rawSister x' y') : x = x' ∧ y = y' := by
  exact @CollapsedTopology.collapsed_law_injective x y x' y' h h' hp

theorem finite_time_domain {t3 t2 : ℝ} (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) :
    FiniteDomain (Real.exp (-t3)) (Real.exp (-t2)) := by
  exact @CollapsedTopology.finite_time_domain t3 t2 ht3 ht2

theorem time_injective {t3 t2 s3 s2 : ℝ}
    (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) (hs3 : 0 ≤ s3) (hs2 : 0 ≤ s2)
    (hp : rawSister (Real.exp (-t3)) (Real.exp (-t2)) =
      rawSister (Real.exp (-s3)) (Real.exp (-s2))) : t3 = s3 ∧ t2 = s2 := by
  exact @CollapsedTopology.time_injective t3 t2 s3 s2 ht3 ht2 hs3 hs2 hp

theorem logarithmic_recovery {x y : ℝ} (h : FiniteDomain x y) :
    0 ≤ -Real.log x ∧ 0 ≤ -Real.log y ∧
    Real.exp (-(-Real.log x)) = x ∧ Real.exp (-(-Real.log y)) = y := by
  exact @CollapsedTopology.logarithmic_recovery x y h

theorem strict_modal_order {x y : ℝ} (h : Interior x y) :
    (sister x y).bc < (sister x y).ac ∧ (sister x y).ac < (sister x y).ab := by
  exact @CollapsedTopology.strict_modal_order x y h

theorem exchange_involutive (p : Law) : exchangeBC (exchangeBC p) = p := by
  exact @CollapsedTopology.exchange_involutive p

theorem exchange_positive {p : Law} (h : PositiveLaw p) : PositiveLaw (exchangeBC p) := by
  exact @CollapsedTopology.exchange_positive p h

theorem outgroup_range {x y : ℝ} (h : Interior x y) :
    0 < outgroupCoord x y ∧ outgroupCoord x y < 7 := by
  exact @CollapsedTopology.outgroup_range x y h

theorem outgroup_positive {x y : ℝ} (h : Interior x y) : PositiveLaw (outgroupA x y) := by
  exact @CollapsedTopology.outgroup_positive x y h

theorem sister_positive {x y : ℝ} (h : Interior x y) : PositiveLaw (sister x y) := by
  exact @CollapsedTopology.sister_positive x y h

theorem outgroup_relabeling (x y : ℝ) :
    outgroupA x y = ⟨(rawOutgroup x y).ac, (rawOutgroup x y).bc,
      (rawOutgroup x y).ab⟩ := by
  exact @CollapsedTopology.outgroup_relabeling x y

theorem topology_contrasts {x y : ℝ} (h : Interior x y) :
    0 < contrast (sister x y) ∧ contrast (exchangeBC (sister x y)) < 0 ∧
      contrast (outgroupA x y) = 0 := by
  exact @CollapsedTopology.topology_contrasts x y h

theorem boundary_alias (x y : ℝ) :
    sister (outgroupCoord x y - 6) 1 = outgroupA x y ∧
    exchangeBC (sister (outgroupCoord x y - 6) 1) = outgroupA x y := by
  exact @CollapsedTopology.boundary_alias x y

theorem star_coordinates (x y : ℝ) :
    uCoord (outgroupA x y) = 8 - outgroupCoord x y ∧
    vCoord (outgroupA x y) = outgroupCoord x y - 6 := by
  exact @CollapsedTopology.star_coordinates x y

theorem star_cubic_margin (s : ℝ) :
    (2 - s) ^ 3 - s = (1 - s) * ((1 - s) ^ 2 + 3 * (1 - s) + 4) := by
  exact @CollapsedTopology.star_cubic_margin s

theorem true_outgroup_in_zone {x y : ℝ} (h : Interior x y)
    (hw : 6 < outgroupCoord x y) : NearStar (outgroupA x y) := by
  exact @CollapsedTopology.true_outgroup_in_zone x y h hw

theorem normalized_uv_sum (p : Law) (h : p.ab + p.ac + p.bc = 1) :
    uCoord p + vCoord p = 2 - 2 * contrast p := by
  exact @CollapsedTopology.normalized_uv_sum p h

theorem positive_contrast_realized {q : Law} (h : NearStar q)
    (hd : 0 < contrast q) : ∃ x y : ℝ, Interior x y ∧ sister x y = q := by
  exact @CollapsedTopology.positive_contrast_realized q h hd

theorem exchange_zone {q : Law} (h : NearStar q) : NearStar (exchangeBC q) := by
  exact @CollapsedTopology.exchange_zone q h

theorem negative_contrast_realized {q : Law} (h : NearStar q)
    (hd : contrast q < 0) :
    ∃ x y : ℝ, Interior x y ∧ exchangeBC (sister x y) = q := by
  exact @CollapsedTopology.negative_contrast_realized q h hd

theorem explicit_true_point :
    Interior (320 / 361 : ℝ) (19 / 20) ∧
    6 < outgroupCoord (320 / 361) (19 / 20) ∧
    outgroupCoord (320 / 361) (19 / 20) = 13 / 2 := by
  exact @CollapsedTopology.explicit_true_point

theorem explicit_empirical_point :
    NearStar (⟨11 / 30, 16 / 45, 5 / 18⟩ : Law) ∧
    contrast (⟨11 / 30, 16 / 45, 5 / 18⟩ : Law) = 1 / 90 := by
  exact @CollapsedTopology.explicit_empirical_point

theorem log_tangent_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (Real.log b - Real.log a) ≤ b - a := by
  exact @CollapsedTopology.log_tangent_le a b ha hb

theorem log_tangent_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    a * (Real.log b - Real.log a) < b - a := by
  exact @CollapsedTopology.log_tangent_lt a b ha hb hne

theorem saturated_score_max {q p : Law} (hq : PositiveLaw q) (hp : PositiveLaw p) :
    score q p ≤ score q q := by
  exact @CollapsedTopology.saturated_score_max q p hq hp

theorem pooled_positive {q : Law} (hq : PositiveLaw q) : PositiveLaw (pooled q) := by
  exact @CollapsedTopology.pooled_positive q hq

theorem pooled_score_identity (q p : Law) (hp : p.ab = p.ac) :
    score q p = score (pooled q) p := by
  exact @CollapsedTopology.pooled_score_identity q p hp

theorem equality_model_bound {q p : Law} (hq : PositiveLaw q) (hp : PositiveLaw p)
    (he : p.ab = p.ac) : score q p ≤ score q (pooled q) := by
  exact @CollapsedTopology.equality_model_bound q p hq hp he

theorem pooling_strict_loss {q : Law} (hq : PositiveLaw q) (hd : contrast q ≠ 0) :
    score q (pooled q) < score q q := by
  exact @CollapsedTopology.pooling_strict_loss q hq hd

theorem finite_ml_failure_ab {q : Law} (hq : NearStar q) (hd : 0 < contrast q) :
    ∃ x y : ℝ, Interior x y ∧ sister x y = q ∧
      score q (pooled q) < score q (sister x y) ∧
      ∀ a b : ℝ, Interior a b → score q (outgroupA a b) ≤ score q (pooled q) := by
  exact @CollapsedTopology.finite_ml_failure_ab q hq hd

theorem finite_ml_failure_ac {q : Law} (hq : NearStar q) (hd : contrast q < 0) :
    ∃ x y : ℝ, Interior x y ∧ exchangeBC (sister x y) = q ∧
      score q (pooled q) < score q (exchangeBC (sister x y)) ∧
      ∀ a b : ℝ, Interior a b → score q (outgroupA a b) ≤ score q (pooled q) := by
  exact @CollapsedTopology.finite_ml_failure_ac q hq hd

theorem conditional_parameter_bounds {p : Law} (hp : PositiveLaw p) :
    0 < conditionalParameter p ∧ conditionalParameter p < 1 := by
  exact @CollapsedTopology.conditional_parameter_bounds p hp

theorem threshold_bc {tau d : ℝ} (ht : 0 ≤ tau) (hd : |d| ≤ tau) :
    thresholdChoice tau d = .bc := by
  exact @CollapsedTopology.threshold_bc tau d ht hd

theorem threshold_ab {tau d estimate : ℝ} (hd : 0 < d)
    (ht : tau < d / 2) (he : |estimate - d| ≤ d / 2) :
    thresholdChoice tau estimate = .ab := by
  exact @CollapsedTopology.threshold_ab tau d estimate hd ht he

theorem threshold_ac {tau d estimate : ℝ} (hd : d < 0) (ht0 : 0 ≤ tau)
    (ht : tau < -d / 2) (he : |estimate - d| ≤ -d / 2) :
    thresholdChoice tau estimate = .ac := by
  exact @CollapsedTopology.threshold_ac tau d estimate hd ht0 ht he

theorem conditional_parameter_sign {p : Law} (hp : PositiveLaw p) :
    (1 / 2 < conditionalParameter p ↔ 0 < contrast p) ∧
    (conditionalParameter p < 1 / 2 ↔ contrast p < 0) ∧
    (conditionalParameter p = 1 / 2 ↔ contrast p = 0) := by
  exact @CollapsedTopology.conditional_parameter_sign p hp

theorem conditional_factorization (i j k : ℕ) {p : Law} (hp : PositiveLaw p) :
    likelihood i j k p = (p.ab + p.ac) ^ (i + j) * p.bc ^ k *
      coinLikelihood i j (conditionalParameter p) := by
  exact @CollapsedTopology.conditional_factorization i j k p hp

theorem rejection_continuous_ab (L : ℕ) (phi : (Fin L → Fin 3) → ℝ) (x : ℝ) :
    Continuous (fun y : ℝ => rejectionProbability L phi (sister x y)) := by
  exact @CollapsedTopology.rejection_continuous_ab L phi x

theorem rejection_continuous_ac (L : ℕ) (phi : (Fin L → Fin 3) → ℝ) (x : ℝ) :
    Continuous (fun y : ℝ => rejectionProbability L phi (exchangeBC (sister x y))) := by
  exact @CollapsedTopology.rejection_continuous_ac L phi x

theorem uniform_testing_obstruction_ab (L : ℕ) (phi : (Fin L → Fin 3) → ℝ)
    {x y alpha : ℝ} (h : Interior x y) (hw : 6 < outgroupCoord x y)
    (hlevel : ∀ a b : ℝ, Interior a b → rejectionProbability L phi (sister a b) ≤ alpha) :
    rejectionProbability L phi (outgroupA x y) ≤ alpha := by
  exact @CollapsedTopology.uniform_testing_obstruction_ab L phi x y alpha h hw hlevel

theorem uniform_testing_obstruction_ac (L : ℕ) (phi : (Fin L → Fin 3) → ℝ)
    {x y alpha : ℝ} (h : Interior x y) (hw : 6 < outgroupCoord x y)
    (hlevel : ∀ a b : ℝ, Interior a b →
      rejectionProbability L phi (exchangeBC (sister a b)) ≤ alpha) :
    rejectionProbability L phi (outgroupA x y) ≤ alpha := by
  exact @CollapsedTopology.uniform_testing_obstruction_ac L phi x y alpha h hw hlevel


end CollapsedTopologyChallenge
