import CollapsedTopology.Model

namespace CollapsedTopology

theorem cubic_identity (x y : ℝ) : cubic (uParam x y) (vParam x y) y = 0 := by
  dsimp [cubic, uParam, vParam]
  ring

theorem cubic_difference (u v y z : ℝ) :
    cubic u v z - cubic u v y = (z - y) * secantFactor u y z := by
  dsimp [cubic, secantFactor]
  ring

theorem secant_lower_bound {u y z : ℝ} (hu : 0 ≤ u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) :
    u ^ 2 / 2 ≤ secantFactor u y z := by
  have ha : 0 ≤ y - u / 2 := sub_nonneg.mpr hy
  have hb : 0 ≤ z - u / 2 := sub_nonneg.mpr hz
  have hid : secantFactor u y z = u ^ 2 / 2 +
      2 * (y - u / 2) ^ 2 + 2 * (z - u / 2) ^ 2 +
      2 * (y - u / 2) * (z - u / 2) +
      2 * u * (y - u / 2) + 2 * u * (z - u / 2) := by
    dsimp [secantFactor]
    ring
  rw [hid]
  nlinarith [sq_nonneg (y - u / 2), sq_nonneg (z - u / 2),
    mul_nonneg ha hb, mul_nonneg hu ha, mul_nonneg hu hb]

theorem cubic_strict_mono {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z) (hyz : y < z) :
    cubic u v y < cubic u v z := by
  have hk := secant_lower_bound (le_of_lt hu) hy hz
  have hk0 : 0 < secantFactor u y z := by nlinarith [sq_pos_of_pos hu]
  have hp := mul_pos (sub_pos.mpr hyz) hk0
  linarith [cubic_difference u v y z]

theorem cubic_unique {u v y z : ℝ} (hu : 0 < u)
    (hy : u / 2 ≤ y) (hz : u / 2 ≤ z)
    (hfy : cubic u v y = 0) (hfz : cubic u v z = 0) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · have := cubic_strict_mono (v := v) hu hy hz h
    linarith
  · exact h
  · have := cubic_strict_mono (v := v) hu hz hy h
    linarith

theorem image_bounds {x y : ℝ} (h : FiniteDomain x y) :
    Feasible (uParam x y) (vParam x y) := by
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  have hx2 : x < 2 := by linarith
  have hu : 0 < uParam x y := by dsimp [uParam]; positivity
  have hv : 0 < vParam x y := by dsimp [vParam]; positivity
  have hyu : y ≤ uParam x y := by
    dsimp [uParam]
    nlinarith [mul_nonneg (le_of_lt hy0) (sub_nonneg.mpr hx1)]
  have hy3 : y ^ 3 ≤ (uParam x y) ^ 3 := by gcongr
  have hv3 : vParam x y ≤ y ^ 3 := by
    dsimp [vParam]
    nlinarith [mul_nonneg (pow_nonneg (le_of_lt hy0) 3) (sub_nonneg.mpr hx1)]
  have hsum : uParam x y + vParam x y ≤ 2 := by
    have hf : 0 ≤ (1 - y) * (2 + x * y * (1 + y)) := by positivity
    dsimp [uParam, vParam]
    nlinarith
  exact ⟨hu, hv, le_trans hv3 hy3, hsum⟩

theorem interior_image_bounds {x y : ℝ} (h : Interior x y) :
    StrictFeasible (uParam x y) (vParam x y) := by
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  have hb := image_bounds ⟨hx0, le_of_lt hx1, hy0, le_of_lt hy1⟩
  have hyu : y ≤ uParam x y := by
    dsimp [uParam]
    nlinarith [mul_nonneg (le_of_lt hy0) (le_of_lt (sub_pos.mpr hx1))]
  have hy3 : y ^ 3 ≤ (uParam x y) ^ 3 := by gcongr
  have hv3 : vParam x y < y ^ 3 := by
    dsimp [vParam]
    nlinarith [mul_pos (pow_pos hy0 3) (sub_pos.mpr hx1)]
  have hsum : uParam x y + vParam x y < 2 := by
    have hf : 0 < (1 - y) * (2 + x * y * (1 + y)) := by positivity
    dsimp [uParam, vParam]
    nlinarith
  exact ⟨hb.1, hb.2.1, lt_of_lt_of_le hv3 hy3, hsum⟩

theorem root_in_bracket {x y : ℝ} (h : FiniteDomain x y) :
    lowerEndpoint (uParam x y) < y ∧ y ≤ upperEndpoint (uParam x y) := by
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  constructor
  · dsimp [lowerEndpoint, uParam]
    nlinarith [mul_pos hx0 hy0]
  · apply le_min
    · dsimp [uParam]
      nlinarith [mul_nonneg (le_of_lt hy0) (sub_nonneg.mpr hx1)]
    · exact hy1

theorem feasible_bracket {u v : ℝ} (h : Feasible u v) :
    lowerEndpoint u < upperEndpoint u ∧
    cubic u v (lowerEndpoint u) < 0 ∧
    0 ≤ cubic u v (upperEndpoint u) := by
  rcases h with ⟨hu, hv, hvu, huv⟩
  have hu2 : u < 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp [lowerEndpoint, upperEndpoint]
    exact lt_min (by linarith) (by linarith)
  · dsimp [lowerEndpoint, cubic]
    nlinarith
  · unfold upperEndpoint
    rcases le_total u 1 with h | h
    · rw [min_eq_left h]
      dsimp [cubic]
      nlinarith
    · rw [min_eq_right h]
      dsimp [cubic]
      nlinarith

theorem feasible_root_exists {u v : ℝ} (h : Feasible u v) :
    ∃ y : ℝ, lowerEndpoint u < y ∧ y ≤ upperEndpoint u ∧ cubic u v y = 0 := by
  obtain ⟨hlr, hl, hr⟩ := feasible_bracket h
  have hc : Continuous (cubic u v) := by unfold cubic; fun_prop
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc (le_of_lt hlr) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (cubic u v (lowerEndpoint u))
      (cubic u v (upperEndpoint u)) from ⟨le_of_lt hl, hr⟩)
  have hly : lowerEndpoint u < y := by
    have hne : lowerEndpoint u ≠ y := by
      intro heq
      rw [heq, hfy] at hl
      exact (lt_irrefl (0 : ℝ)) hl
    exact lt_of_le_of_ne hy.1 hne
  exact ⟨y, hly, hy.2, hfy⟩

theorem inverse_from_root {u v y : ℝ} (hu : 0 < u)
    (hly : lowerEndpoint u < y) (hyu : y ≤ upperEndpoint u)
    (hfy : cubic u v y = 0) :
    FiniteDomain (inverseX u y) y ∧
    uParam (inverseX u y) y = u ∧ vParam (inverseX u y) y = v := by
  have hy0 : 0 < y := by dsimp [lowerEndpoint] at hly; linarith
  have hy1 : y ≤ 1 := le_trans hyu (min_le_right _ _)
  have hyu' : y ≤ u := le_trans hyu (min_le_left _ _)
  have hx0 : 0 < inverseX u y := by
    have hd : u / y < 2 := (div_lt_iff₀ hy0).2 (by dsimp [lowerEndpoint] at hly; linarith)
    dsimp [inverseX]
    linarith
  have hx1 : inverseX u y ≤ 1 := by
    have hd : 1 ≤ u / y := (le_div_iff₀ hy0).2 (by simpa using hyu')
    dsimp [inverseX]
    linarith
  refine ⟨⟨hx0, hx1, hy0, hy1⟩, ?_, ?_⟩
  · dsimp [uParam, inverseX]
    field_simp [ne_of_gt hy0]
    <;> ring
  · calc
      vParam (inverseX u y) y = 2 * y ^ 3 - u * y ^ 2 := by
        dsimp [vParam, inverseX]
        field_simp [ne_of_gt hy0]
        <;> ring
      _ = v := by dsimp [cubic] at hfy; linarith

theorem feasible_iff {u v : ℝ} :
    Feasible u v ↔ ∃ x y : ℝ, FiniteDomain x y ∧ uParam x y = u ∧ vParam x y = v := by
  constructor
  · intro h
    obtain ⟨y, hly, hyu, hfy⟩ := feasible_root_exists h
    exact ⟨inverseX u y, y, inverse_from_root h.1 hly hyu hfy⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact image_bounds h

theorem strict_feasible_iff {u v : ℝ} :
    StrictFeasible u v ↔ ∃ x y : ℝ, Interior x y ∧ uParam x y = u ∧ vParam x y = v := by
  constructor
  · intro h
    obtain ⟨x, y, hd, hu, hv⟩ := feasible_iff.mp ⟨h.1, h.2.1,
      le_of_lt h.2.2.1, le_of_lt h.2.2.2⟩
    have hx1 : x < 1 := by
      by_contra hn
      have hx : x = 1 := le_antisymm hd.2.1 (le_of_not_gt hn)
      have heq : v = u ^ 3 := by
        rw [← hu, ← hv, hx]
        simp [uParam, vParam] <;> ring
      linarith [h.2.2.1]
    have hy1 : y < 1 := by
      by_contra hn
      have hy : y = 1 := le_antisymm hd.2.2.2 (le_of_not_gt hn)
      have heq : u + v = 2 := by
        rw [← hu, ← hv, hy]
        dsimp [uParam, vParam]
        ring
      linarith [h.2.2.2]
    exact ⟨x, y, ⟨hd.1, hx1, hd.2.2.1, hy1⟩, hu, hv⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact interior_image_bounds h

theorem parameter_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hu : uParam x y = uParam x' y') (hv : vParam x y = vParam x' y') :
    x = x' ∧ y = y' := by
  have hb := root_in_bracket h
  have hb' := root_in_bracket h'
  have hu0 := (image_bounds h).1
  have hy : y = y' := by
    apply cubic_unique hu0 (le_of_lt hb.1)
    · rw [hu]
      exact le_of_lt hb'.1
    · exact cubic_identity x y
    · rw [hu, hv]
      exact cubic_identity x' y'
  refine ⟨?_, hy⟩
  rw [← hy] at hu
  dsimp [uParam] at hu
  have he := mul_left_cancel₀ (ne_of_gt h.2.2.1) hu
  linarith

theorem collapsed_law_injective {x y x' y' : ℝ}
    (h : FiniteDomain x y) (h' : FiniteDomain x' y')
    (hp : rawSister x y = rawSister x' y') : x = x' ∧ y = y' := by
  rw [first_event_law, first_event_law] at hp
  apply parameter_injective h h'
  · rw [← (law_coordinates x y).1, ← (law_coordinates x' y').1, hp]
  · rw [← (law_coordinates x y).2, ← (law_coordinates x' y').2, hp]

theorem finite_time_domain {t3 t2 : ℝ} (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) :
    FiniteDomain (Real.exp (-t3)) (Real.exp (-t2)) := by
  refine ⟨Real.exp_pos _, ?_, Real.exp_pos _, ?_⟩
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by linarith)

theorem time_injective {t3 t2 s3 s2 : ℝ}
    (ht3 : 0 ≤ t3) (ht2 : 0 ≤ t2) (hs3 : 0 ≤ s3) (hs2 : 0 ≤ s2)
    (hp : rawSister (Real.exp (-t3)) (Real.exp (-t2)) =
      rawSister (Real.exp (-s3)) (Real.exp (-s2))) : t3 = s3 ∧ t2 = s2 := by
  obtain ⟨h3, h2⟩ := collapsed_law_injective (finite_time_domain ht3 ht2)
    (finite_time_domain hs3 hs2) hp
  constructor
  · have := Real.exp_injective h3
    linarith
  · have := Real.exp_injective h2
    linarith

theorem logarithmic_recovery {x y : ℝ} (h : FiniteDomain x y) :
    0 ≤ -Real.log x ∧ 0 ≤ -Real.log y ∧
    Real.exp (-(-Real.log x)) = x ∧ Real.exp (-(-Real.log y)) = y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (Real.log_nonpos_iff (le_of_lt h.1)).mpr h.2.1
    linarith
  · have := (Real.log_nonpos_iff (le_of_lt h.2.2.1)).mpr h.2.2.2
    linarith
  · simpa using Real.exp_log h.1
  · simpa using Real.exp_log h.2.2.1

theorem strict_modal_order {x y : ℝ} (h : Interior x y) :
    (sister x y).bc < (sister x y).ac ∧ (sister x y).ac < (sister x y).ab := by
  obtain ⟨_, hv, _, hsum⟩ := interior_image_bounds h
  obtain ⟨hab, hac⟩ := modal_gaps x y
  constructor <;> linarith

end CollapsedTopology
