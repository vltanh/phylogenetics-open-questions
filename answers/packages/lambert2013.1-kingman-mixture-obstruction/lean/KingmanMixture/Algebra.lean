import KingmanMixture.Defs

namespace KingmanMixture

lemma ageSum_shift (xs : List ℝ) (z : ℝ) :
    ageSum (xs.map (fun x => x + z)) = ageSum xs + (xs.length : ℝ) * z := by
  induction xs with
  | nil => simp [ageSum]
  | cons x xs ih =>
      simp only [List.map_cons, ageSum, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

lemma ageSquareSum_shift (xs : List ℝ) (z : ℝ) :
    ageSquareSum (xs.map (fun x => x + z)) =
      ageSquareSum xs + 2 * z * ageSum xs + (xs.length : ℝ) * z ^ 2 := by
  induction xs with
  | nil => simp [ageSquareSum, ageSum]
  | cons x xs ih =>
      simp only [List.map_cons, ageSquareSum, ageSum, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring

/-- The exact deterministic identities behind the moment update. -/
theorem insert_shift_totals (xs : List ℝ) (z : ℝ) :
    ageSum (insertShift z xs) = ageSum xs + ((xs.length : ℝ) + 1) * z ∧
    ageSquareSum (insertShift z xs) =
      ageSquareSum xs + 2 * z * ageSum xs + ((xs.length : ℝ) + 1) * z ^ 2 := by
  constructor
  · simp only [insertShift, ageSum, ageSum_shift]
    ring
  · simp only [insertShift, ageSquareSum, ageSquareSum_shift]
    ring

lemma nodeAges_length {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (nodeAges W k ω).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [nodeAges, insertShift, ih, Nat.add_assoc]

lemma totalAge_succ {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    totalAge W (k + 1) ω = totalAge W k ω + ((k : ℝ) + 2) * W (k + 1) ω := by
  have h := (insert_shift_totals (nodeAges W k ω) (W (k + 1) ω)).1
  rw [totalAge, nodeAges, h]
  simp only [totalAge, nodeAges_length, Nat.cast_add, Nat.cast_one]
  ring

lemma squaredAgeSum_succ {Ω : Type*} (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    squaredAgeSum W (k + 1) ω = squaredAgeSum W k ω +
      2 * W (k + 1) ω * totalAge W k ω + ((k : ℝ) + 2) * (W (k + 1) ω) ^ 2 := by
  have h := (insert_shift_totals (nodeAges W k ω) (W (k + 1) ω)).2
  rw [squaredAgeSum, nodeAges, h]
  simp only [squaredAgeSum, totalAge, nodeAges_length, Nat.cast_add, Nat.cast_one]
  ring

/-- The raw totals give precisely the moments of uniform sampling without replacement. -/
theorem raw_moment_identities (k : ℕ) :
    (kingmanRaw k).total = ((k : ℝ) + 1) * nodeMean k ∧
    (kingmanRaw k).totalSq - (kingmanRaw k).squareSum =
      ((k : ℝ) + 1) * (k : ℝ) * nodePair k := by
  induction k with
  | zero => norm_num [kingmanRaw, nodeMean, nodePair]
  | succ k ih =>
      have hd : (k : ℝ) + 2 ≠ 0 := by positivity
      constructor
      · simp only [kingmanRaw, extendRaw, nodeMean, Nat.cast_add, Nat.cast_one]
        rw [ih.1]
        field_simp [hd]
        ring
      · simp only [kingmanRaw, extendRaw, nodePair, Nat.cast_add, Nat.cast_one]
        have hrewrite :
            ((kingmanRaw k).totalSq +
              2 * ((k : ℝ) + 2) * gapMean k * (kingmanRaw k).total +
              2 * ((k : ℝ) + 2) ^ 2 * (gapMean k) ^ 2) -
            ((kingmanRaw k).squareSum + 2 * gapMean k * (kingmanRaw k).total +
              2 * ((k : ℝ) + 2) * (gapMean k) ^ 2) =
            ((kingmanRaw k).totalSq - (kingmanRaw k).squareSum) +
              2 * ((k : ℝ) + 1) * gapMean k * (kingmanRaw k).total +
              2 * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (gapMean k) ^ 2 := by ring
        rw [hrewrite, ih.1, ih.2]
        field_simp [hd]
        ring

/-- Uniform shift and insertion gives an exact covariance recursion. -/
theorem covariance_recursion (k : ℕ) :
    nodeCov (k + 1) = (k : ℝ) / ((k : ℝ) + 2) * nodeCov k +
      (gapMean k) ^ 2 - (nodeMean k) ^ 2 / ((k : ℝ) + 2) ^ 2 := by
  have hd : (k : ℝ) + 2 ≠ 0 := by positivity
  unfold nodeCov
  rw [nodePair, nodeMean]
  field_simp [hd]
  ring

/-- A bound on the mean age that is sufficient for the strict covariance sign. -/
theorem nodeMean_lower_bound (k : ℕ) : 2 / ((k : ℝ) + 2) ≤ nodeMean k := by
  induction k with
  | zero => norm_num [nodeMean]
  | succ k ih =>
      have h2 : 0 < (k : ℝ) + 2 := by positivity
      have h3 : 0 < (k : ℝ) + 3 := by positivity
      have hc : 0 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left ih hc
      have hbase : 2 / ((k : ℝ) + 3) ≤ gapMean k +
          ((k : ℝ) + 1) / ((k : ℝ) + 2) * (2 / ((k : ℝ) + 2)) := by
        have hid : gapMean k +
            ((k : ℝ) + 1) / ((k : ℝ) + 2) * (2 / ((k : ℝ) + 2)) -
            2 / ((k : ℝ) + 3) =
            2 * ((k : ℝ) + 1) / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3)) := by
          unfold gapMean
          field_simp [ne_of_gt h2, ne_of_gt h3]
          ring
        have hp : 0 ≤ 2 * ((k : ℝ) + 1) /
            (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3)) := by positivity
        linarith
      simpa [nodeMean, Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℝ) + 2 = 3 by norm_num] using
        hbase.trans (add_le_add_right hmul (gapMean k))

lemma gap_lt_scaled_mean (k : ℕ) :
    gapMean k < nodeMean k / ((k : ℝ) + 2) := by
  have h2 : 0 < (k : ℝ) + 2 := by positivity
  have h3 : 0 < (k : ℝ) + 3 := by positivity
  have hlo := nodeMean_lower_bound k
  have hscaled := div_le_div_of_nonneg_right hlo (le_of_lt h2)
  have hstrict : gapMean k < (2 / ((k : ℝ) + 2)) / ((k : ℝ) + 2) := by
    have hid : (2 / ((k : ℝ) + 2)) / ((k : ℝ) + 2) - gapMean k =
        2 / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3)) := by
      unfold gapMean
      field_simp [ne_of_gt h2, ne_of_gt h3]
      ring
    have hp : 0 < 2 / (((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 3)) := by positivity
    linarith
  exact hstrict.trans_le hscaled

/-- Negative covariance for every n=k+3 ≥ 3, with no fixed-size restriction. -/
theorem nodeCov_strictly_negative (k : ℕ) : nodeCov (k + 1) < 0 := by
  have hnonpos : ∀ j, nodeCov j ≤ 0 := by
    intro j
    induction j with
    | zero => norm_num [nodeCov, nodePair, nodeMean]
    | succ j ih =>
        have hc : 0 ≤ (j : ℝ) / ((j : ℝ) + 2) := by positivity
        have hprod := mul_nonpos_of_nonneg_of_nonpos hc ih
        have hg : 0 ≤ gapMean j := by unfold gapMean; positivity
        have hgt := gap_lt_scaled_mean j
        have hscaled : 0 ≤ nodeMean j / ((j : ℝ) + 2) := hg.trans (le_of_lt hgt)
        have hsquare : (gapMean j) ^ 2 < (nodeMean j / ((j : ℝ) + 2)) ^ 2 :=
          (sq_lt_sq₀ hg hscaled).2 hgt
        rw [div_pow] at hsquare
        rw [covariance_recursion]
        linarith
  have hc : 0 ≤ (k : ℝ) / ((k : ℝ) + 2) := by positivity
  have hprod := mul_nonpos_of_nonneg_of_nonpos hc (hnonpos k)
  have hg : 0 ≤ gapMean k := by unfold gapMean; positivity
  have hgt := gap_lt_scaled_mean k
  have hscaled : 0 ≤ nodeMean k / ((k : ℝ) + 2) := hg.trans (le_of_lt hgt)
  have hsquare : (gapMean k) ^ 2 < (nodeMean k / ((k : ℝ) + 2)) ^ 2 :=
    (sq_lt_sq₀ hg hscaled).2 hgt
  rw [div_pow] at hsquare
  rw [covariance_recursion]
  linarith

theorem three_tip_covariance : nodeCov 1 = -(5 / 36 : ℝ) := by
  norm_num [nodeCov, nodePair, nodeMean, gapMean]

end KingmanMixture
