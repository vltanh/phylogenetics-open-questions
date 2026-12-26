import CollapsedTopology.Defs

namespace CollapsedTopology

theorem root_race_values :
    rootFourA = ⟨7 / 18, 7 / 18, 2 / 9⟩ ∧
    rootFourC = ⟨2 / 9, 7 / 18, 7 / 18⟩ := by
  constructor <;> ext <;> norm_num [rootFourA, rootFourC, rootThree]

theorem internal_mass (y : ℝ) : stayTwo y + reachOne y + hitAB y = 1 := by
  dsimp [hitAB]
  ring

theorem internal_nonnegative {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ stayTwo y ∧ 0 ≤ reachOne y ∧ 0 ≤ hitAB y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1)]
  have hy3 : y ^ 3 ≤ y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy2)]
  refine ⟨by dsimp [stayTwo]; positivity, by dsimp [reachOne]; linarith, ?_⟩
  dsimp [hitAB, stayTwo, reachOne]
  nlinarith

theorem internal_semigroup (a b : ℝ) :
    stayTwo (a * b) = stayTwo a * stayTwo b ∧
    reachOne (a * b) = stayTwo a * reachOne b + reachOne a * b := by
  constructor <;> dsimp [stayTwo, reachOne] <;> ring

theorem internal_initial : stayTwo 1 = 1 ∧ reachOne 1 = 0 ∧ hitAB 1 = 0 := by
  norm_num [stayTwo, reachOne, hitAB]

private theorem exp_neg_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using ((hasDerivAt_id t).neg).exp

theorem stayTwo_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => stayTwo (Real.exp (-s)))
      (-3 * stayTwo (Real.exp (-t))) t := by
  convert (exp_neg_derivative t).pow 3 using 1
  · funext s
    rfl
  · simp [stayTwo] <;> ring

theorem reachOne_derivative (t : ℝ) :
    HasDerivAt (fun s : ℝ => reachOne (Real.exp (-s)))
      (stayTwo (Real.exp (-t)) - reachOne (Real.exp (-t))) t := by
  have h := ((exp_neg_derivative t).sub (stayTwo_derivative t)).div_const 2
  convert h using 1
  · funext s
    simp [reachOne, stayTwo]
  · dsimp [reachOne, stayTwo]
    ring

theorem root_weights_sum (x y : ℝ) :
    earlyWeight x y + oneRootWeight x y + twoRootWeight x y = 1 := by
  dsimp [earlyWeight, oneRootWeight, twoRootWeight, hitAB, stayTwo, reachOne]
  ring

theorem first_event_law (x y : ℝ) : rawSister x y = sister x y := by
  ext <;> dsimp [rawSister, sister, earlyWeight, oneRootWeight, twoRootWeight,
    hitAB, stayTwo, reachOne, rootFourA, rootThree] <;> ring

theorem first_event_outgroup_law (x y : ℝ) : rawOutgroup x y = outgroup x y := by
  ext <;> dsimp [rawOutgroup, outgroup, rootFourC, rootThree] <;> ring

theorem sister_isLaw {x y : ℝ} (h : FiniteDomain x y) : IsLaw (sister x y) := by
  rcases h with ⟨hx0, hx1, hy0, hy1⟩
  rcases internal_nonnegative (le_of_lt hy0) hy1 with ⟨hs, hr, hh⟩
  have hxbar : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hybar : 0 ≤ 1 - y := sub_nonneg.mpr hy1
  have he : 0 ≤ earlyWeight x y := by
    dsimp [earlyWeight]
    positivity
  have ho : 0 ≤ oneRootWeight x y := by
    dsimp [oneRootWeight]
    positivity
  have ht : 0 ≤ twoRootWeight x y := by
    dsimp [twoRootWeight, stayTwo]
    positivity
  rw [← first_event_law]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [rawSister, rootFourA, rootThree]
    positivity
  · dsimp [rawSister, rootFourA, rootThree]
    positivity
  · dsimp [rawSister, rootFourA, rootThree]
    positivity
  · dsimp [rawSister, earlyWeight, oneRootWeight, twoRootWeight,
      hitAB, stayTwo, reachOne, rootFourA, rootThree]
    ring

theorem law_coordinates (x y : ℝ) :
    uCoord (sister x y) = uParam x y ∧
    vCoord (sister x y) = vParam x y := by
  constructor <;> dsimp [uCoord, vCoord, sister, uParam, vParam] <;> ring

theorem law_from_coordinates (x y : ℝ) :
    sister x y = uvLaw (uParam x y) (vParam x y) := by
  ext <;> dsimp [sister, uvLaw, uParam, vParam] <;> ring

theorem reconstruct_normalized_law {p : Law} (h : p.ab + p.ac + p.bc = 1) :
    uvLaw (uCoord p) (vCoord p) = p := by
  ext <;> dsimp [uvLaw, uCoord, vCoord] <;> linarith

theorem modal_gaps (x y : ℝ) :
    (sister x y).ab - (sister x y).ac =
      (2 - uParam x y - vParam x y) / 2 ∧
    (sister x y).ac - (sister x y).bc = vParam x y / 6 := by
  constructor <;> dsimp [sister, uParam, vParam] <;> ring

end CollapsedTopology
