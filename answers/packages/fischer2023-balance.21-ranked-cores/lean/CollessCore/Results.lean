module

public import CollessCore.Defs

@[expose] public section

namespace CollessCore
open Filter Finset Set
open scoped Topology

/-- The logarithmic form of the lower count bound from unordered equal-root splits. -/
theorem log_lower {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a^2 ≤ 2*b) :
    2 * Real.log (a : ℝ) - Real.log 2 ≤ Real.log (b : ℝ) := by
  have h' : (a : ℝ)^2 ≤ 2 * (b : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (a : ℝ)^2) h'
  rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)] at hlog
  norm_num at hlog
  linarith

/-- Comparing with the unordered pair at the largest slack gives the upper log bound. -/
theorem log_upper {a b cap : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < cap)
    (h : b ≤ cap * a^2) :
    Real.log (b : ℝ) ≤ 2 * Real.log (a : ℝ) + Real.log (cap : ℝ) := by
  have h' : (b : ℝ) ≤ (cap : ℝ) * (a : ℝ)^2 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (b : ℝ)) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  norm_num at hlog
  linarith

/-- A fixed numerator divided by a growing dyadic denominator tends to zero. -/
theorem constant_over_dyadic (q : ℕ) (c : ℝ) :
    Tendsto (fun m : ℕ => c / (2 : ℝ)^(m+q)) atTop (𝓝 0) := by
  have base : Tendsto (fun m : ℕ => ((1 : ℝ) / 2)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun m : ℕ => (c / (2 : ℝ)^q) * ((1 : ℝ) / 2)^m)
      atTop (𝓝 ((c / (2 : ℝ)^q) * 0)) := tendsto_const_nhds.mul base
  have he : (fun m : ℕ => c / (2 : ℝ)^(m+q)) =
      (fun m : ℕ => (c / (2 : ℝ)^q) * ((1 : ℝ) / 2)^m) := by
    ext m
    rw [pow_add, div_pow, one_pow]
    ring
  simpa only [he, mul_zero] using hmul

/-- The shifted normalized logarithms are increasing when the counts admit the doubling bound. -/
theorem shifted_monotone (a : ℕ → ℕ) (q : ℕ) (positive : ∀ m, 0 < a m)
    (square : ∀ m, a m ^ 2 ≤ 2 * a (m+1)) :
    Monotone (fun m : ℕ => Real.log (a m : ℝ)/(2 : ℝ)^(m+q) -
      Real.log 2/(2 : ℝ)^(m+q)) := by
  apply monotone_nat_of_le_succ
  intro m
  have turns : m+1+q = m+q+1 := by omega
  simp only [turns, pow_succ, ← sub_div]
  rw [div_mul_eq_div_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hlog := log_lower (positive m) (positive (m+1)) (square m)
  have lifted := (div_le_div_iff_of_pos_right (show 0 < (2 : ℝ)^(m+q) by positivity)).mpr
    (show 2 * (Real.log (a m : ℝ) - Real.log 2) ≤ Real.log (a (m+1) : ℝ) - Real.log 2 by linarith)
  rw [mul_div_assoc, mul_comm (2 : ℝ)] at lifted
  exact lifted

/-- On any fixed dyadic ray, count positivity, doubling and a uniform log bound imply convergence. -/
theorem ray_limit (q p : ℕ)
    (positive : ∀ m : ℕ, 0 < count (2^m * (2^q+p)))
    (square : ∀ m : ℕ, count (2^m * (2^q+p)) ^ 2 ≤ 2 * count (2^(m+1) * (2^q+p)))
    (bounded : BddAbove (Set.range (rayTerm q p))) :
    Tendsto (rayTerm q p) atTop (𝓝 (entropy q p)) := by
  have hmono := shifted_monotone (fun m => count (2^m * (2^q+p))) q positive square
  obtain ⟨B, hB⟩ := bounded
  have hbdd : BddAbove (Set.range fun m : ℕ =>
      rayTerm q p m - Real.log 2/(2 : ℝ)^(m+q)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    have h : rayTerm q p m ≤ B := hB (mem_range_self m)
    exact (sub_le_self _ (by positivity)).trans h
  have hlim : Tendsto (fun m : ℕ => rayTerm q p m - Real.log 2/(2 : ℝ)^(m+q))
      atTop (𝓝 (entropy q p)) := tendsto_atTop_ciSup hmono hbdd
  have combine := hlim.add (constant_over_dyadic q (Real.log 2))
  simpa only [sub_add_cancel, add_zero] using combine

/-- If a ray has a shifted logarithm above zero at a finite index, its supremum is positive. -/
theorem positive_interior (q p seed : ℕ)
    (many : 2 < count (2^seed * (2^q+p)))
    (bounded : BddAbove (Set.range (rayTerm q p))) : 0 < entropy q p := by
  obtain ⟨B, hB⟩ := bounded
  have hbdd : BddAbove (Set.range fun m : ℕ =>
      rayTerm q p m - Real.log 2/(2 : ℝ)^(m+q)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (sub_le_self _ (by positivity)).trans (hB (mem_range_self m))
  have seed_le := le_csSup hbdd (mem_range_self seed)
  have seed_pos : 0 < rayTerm q p seed - Real.log 2/(2 : ℝ)^(seed+q) := by
    rw [rayTerm, ← sub_div]
    have few : (2 : ℝ) < (count (2^seed * (2^q+p)) : ℝ) := by exact_mod_cast many
    exact div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) few)) (by positivity)
  exact seed_pos.trans_le seed_le

/-- The finite Takagi sum takes the exact value at a reciprocal power of two. -/
theorem takagi_endpoint (k : ℕ) : takagiDyadic k 1 = (k : ℝ) / (2 : ℝ)^k := by
  unfold takagiDyadic
  calc
    _ = ∑ _i ∈ Finset.range k, (1 : ℝ) / (2 : ℝ)^k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik := Finset.mem_range.mp hi
      have hpow : 2^i < (2 : ℕ)^k := Nat.pow_lt_pow_right (by decide) hik
      have twice : 2^i + 2^i ≤ (2 : ℕ)^k := by
        simpa [pow_succ, Nat.mul_two] using
          (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i+1 ≤ k by omega))
      simp only [mul_one, Nat.mod_eq_of_lt hpow, min_eq_left (show 2^i ≤ 2^k - 2^i by omega),
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    _ = (k : ℝ) / (2 : ℝ)^k := by simp [div_eq_mul_inv]

theorem powerRow_positive (m k : ℕ) : 0 < powerRow m k := by
  induction m generalizing k with
  | zero => simp [powerRow]
  | succ m ih =>
    rw [powerRow, Finset.sum_range_succ]
    have h : 0 < (powerRow m k + 1).choose 2 := Nat.choose_pos (by have := ih k; omega)
    omega

theorem powerRow_monotone (m : ℕ) : Monotone (powerRow m) := by
  cases m with
  | zero => exact fun _ _ _ => le_rfl
  | succ m =>
    apply monotone_nat_of_le_succ
    intro k
    simp only [powerRow, Finset.sum_range_succ]
    omega

private theorem twice_choose (a : ℕ) : 2 * (a+1).choose 2 = (a+1)*a := by
  simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (a+1) 1

/-- The prefix-sum recurrence implies both growth inequalities for every row and slack. -/
theorem powerRow_step (m k : ℕ) :
    powerRow m k ^ 2 ≤ 2 * powerRow (m+1) k ∧
    powerRow (m+1) k ≤ (k+1) * powerRow m k ^ 2 := by
  have low : (powerRow m k + 1).choose 2 ≤ powerRow (m+1) k := by
    rw [powerRow, Finset.sum_range_succ]
    omega
  constructor
  · have := twice_choose (powerRow m k)
    nlinarith
  · rw [powerRow]
    calc
      _ ≤ ∑ _i ∈ Finset.range (k+1), powerRow m k ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := powerRow_monotone m (show i ≤ k by have := Finset.mem_range.mp hi; omega)
        have he := twice_choose (powerRow m i)
        have hp := powerRow_positive m i
        have hr : powerRow m i ^ 2 ≤ powerRow m k ^ 2 := Nat.pow_le_pow_left hi' 2
        nlinarith
      _ = _ := by simp

/-- Certified finite enclosures once the compressed row is identified with the ray counts. -/
theorem entropy_interval (m k : ℕ)
    (row : ∀ i : ℕ, count (2^i * (2^k+1)) = powerRow i k)
    (lim : Tendsto (rayTerm k 1) atTop (𝓝 (entropy k 1))) :
    (Real.log (powerRow m k : ℝ) - Real.log 2) / (2 : ℝ)^m ≤ (2 : ℝ)^k * entropy k 1 ∧
    (2 : ℝ)^k * entropy k 1 ≤ (Real.log (powerRow m k : ℝ) + Real.log (k+1 : ℕ)) / (2 : ℝ)^m := by
  let a : ℕ → ℕ := fun i => powerRow i k
  have normal : Tendsto (fun i : ℕ => Real.log (a i : ℝ)/(2 : ℝ)^i) atTop
      (𝓝 ((2 : ℝ)^k * entropy k 1)) := by
    have scale : Tendsto (fun i : ℕ => (2 : ℝ)^k * rayTerm k 1 i) atTop
        (𝓝 ((2 : ℝ)^k * entropy k 1)) := tendsto_const_nhds.mul lim
    have eq : (fun i : ℕ => (2 : ℝ)^k * rayTerm k 1 i) =
        (fun i : ℕ => Real.log (a i : ℝ)/(2 : ℝ)^i) := by
      ext i
      rw [rayTerm, row, pow_add]
      change (2 : ℝ)^k * (Real.log (a i : ℝ) / ((2 : ℝ)^i * (2 : ℝ)^k)) = _
      field_simp
    simpa only [eq] using scale
  have low := shifted_monotone a 0 (fun i => powerRow_positive i k)
    (fun i => (powerRow_step i k).1)
  simp only [Nat.add_zero] at low
  have high : Antitone (fun i : ℕ => Real.log (a i : ℝ)/(2 : ℝ)^i +
      Real.log (k+1 : ℕ)/(2 : ℝ)^i) := by
    apply antitone_nat_of_succ_le
    intro i
    simp only [← add_div, pow_succ]
    rw [div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hlog := log_upper (powerRow_positive i k) (powerRow_positive (i+1) k)
      (by omega : 0 < k+1) (powerRow_step i k).2
    have lifted := (div_le_div_iff_of_pos_right (show 0 < (2 : ℝ)^i by positivity)).mpr
      (show Real.log (a (i+1) : ℝ) + Real.log (k+1 : ℕ) ≤
        2 * (Real.log (a i : ℝ) + Real.log (k+1 : ℕ)) by
          change Real.log (powerRow (i+1) k : ℝ) + _ ≤ 2 * (Real.log (powerRow i k : ℝ) + _)
          linarith)
    rw [mul_div_assoc, mul_comm (2 : ℝ)] at lifted
    exact lifted
  have lowLim := normal.sub (constant_over_dyadic 0 (Real.log 2))
  have highLim := normal.add (constant_over_dyadic 0 (Real.log (k+1 : ℕ)))
  simp only [sub_zero, add_zero] at lowLim highLim
  constructor
  · rw [sub_div]
    exact ge_of_tendsto lowLim (eventually_atTop.2 ⟨m, fun _ hi => low hi⟩)
  · rw [add_div]
    exact le_of_tendsto highLim (eventually_atTop.2 ⟨m, fun _ hi => high hi⟩)

/-- The endpoint count asymptotic implies vanishing entropy relative to the exact Takagi score. -/
theorem score_profile_ratio
    (asymptotic : Tendsto (fun k : ℕ => (2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ))
      atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => entropy k 1 / takagiDyadic k 1) atTop (𝓝 0) := by
  have logReal : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have logNat := logReal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have product := asymptotic.mul logNat
  rw [mul_zero] at product
  refine product.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
  change ((2 : ℝ)^k * entropy k 1 / Real.log (k : ℝ)) * (Real.log (k : ℝ) / (k : ℝ)) =
    entropy k 1 / takagiDyadic k 1
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [takagi_endpoint]
  field_simp

/-- Multiplying numerator and denominator by the same power shifts the ray. -/
theorem representation_shift (q p d m : ℕ) :
    rayTerm (q+d) (2^d*p) m = rayTerm q p (m+d) := by
  unfold rayTerm
  rw [show m + (q+d) = m+d+q by omega]
  have numerator : (2 : ℕ)^m * (2^(q+d)+2^d*p) = 2^(m+d)*(2^q+p) := by
    simp only [pow_add]
    ring
  rw [numerator]

/-- The limit is independent of rescaling a dyadic representation. -/
theorem representation (q p d : ℕ)
    (base : Tendsto (rayTerm q p) atTop (𝓝 (entropy q p)))
    (rescaled : Tendsto (rayTerm (q+d) (2^d*p)) atTop (𝓝 (entropy (q+d) (2^d*p)))) :
    entropy q p = entropy (q+d) (2^d*p) := by
  have shift := (tendsto_add_atTop_iff_nat d).2 base
  have congruence : (fun m : ℕ => rayTerm q p (m+d)) = rayTerm (q+d) (2^d*p) := by
    funext m
    exact (representation_shift q p d m).symm
  rw [congruence] at shift
  exact tendsto_nhds_unique shift rescaled

/-- The reflection of ranked placements induces reflection of the dyadic entropy. -/
theorem entropy_reflection (q p : ℕ) (hp : p ≤ 2^q)
    (reflect : ∀ (h s : ℕ), s ≤ 2^h → count (2^h+s) = count (2^(h+1)-s)) :
    entropy q p = entropy q (2^q-p) := by
  have each (m : ℕ) : rayTerm q p m = rayTerm q (2^q-p) m := by
    have fit : 2^m*p ≤ 2^(m+q) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ hp
    have left_index : 2^m*(2^q+p) = 2^(m+q)+2^m*p := by rw [pow_add, Nat.mul_add]
    have right_index : 2^(m+q+1)-2^m*p = 2^m*(2^q+(2^q-p)) := by
      simp only [pow_succ, pow_add, Nat.mul_add, Nat.mul_sub_left_distrib] at *
      omega
    rw [rayTerm, rayTerm, left_index, reflect (m+q) (2^m*p) fit, right_index]
  unfold entropy
  simp only [each]

end CollessCore
