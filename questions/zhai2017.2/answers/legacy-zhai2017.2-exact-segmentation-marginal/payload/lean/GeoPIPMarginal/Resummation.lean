import GeoPIPMarginal.Coding

namespace GeoPIPMarginal

open scoped BigOperators

/-- Independent categorical labels can be summed out before the empty-block reduction. -/
theorem mixture_factorization {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (w : α → β → ℝ) :
    (∑ r : α → β, ∏ i, w i (r i)) = ∏ i, ∑ a, w i a :=
  (Fintype.prod_sum w).symm

/-- The empty-block probability is a probability-weighted mixture. -/
theorem mixture_empty_bounds {α : Type*} [Fintype α] (w e : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hsum : ∑ a, w a = 1)
    (he0 : ∀ a, 0 ≤ e a) (he1 : ∀ a, e a ≤ 1) :
    0 ≤ ∑ a, w a * e a ∧ (∑ a, w a * e a) ≤ 1 := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (he0 a))
  · calc
      (∑ a, w a * e a) ≤ ∑ a, w a * 1 :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (he1 a) (hw a))
      _ = 1 := by simpa using hsum

theorem ratio_bounds {rho e : ℝ} (hr0 : 0 < rho) (hr1 : rho ≤ 1)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ (1 - rho) * e ∧ (1 - rho) * e < 1 := by
  constructor
  · exact mul_nonneg (by linarith) he0
  · have h := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 1 - rho by linarith)
    nlinarith

theorem runWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (k : ℕ) (r : Runs k) :
    0 ≤ runWeight s k r := by
  induction k with
  | zero => exact pow_nonneg hs r
  | succ k ih => exact mul_nonneg (pow_nonneg hs r.1) (ih r.2)

/-- Absolute convergence and exact mass of all k+1 zero-run choices. -/
theorem hasSum_runWeight {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (runWeight s k) ((1 - s)⁻¹ ^ (k + 1)) := by
  have hg : HasSum (fun z : ℕ => s ^ z) (1 - s)⁻¹ :=
    hasSum_geometric_of_abs_lt_one (by simpa [abs_of_nonneg hs0] using hs1)
  induction k with
  | zero =>
    change HasSum (fun z : ℕ => s ^ z) ((1 - s)⁻¹ ^ (0 + 1))
    simpa only [Nat.zero_add, pow_one] using hg
  | succ k ih =>
    have hm := hg.summable.mul_of_nonneg ih.summable
      (fun z => pow_nonneg hs0 z) (fun r => runWeight_nonneg hs0 k r)
    change HasSum (fun r : ℕ × Runs k => s ^ r.1 * runWeight s k r.2) _
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hg.mul ih hm

/-- The canonical raw-history weight factors pointwise into an ordinary scalar and zero-run weights. -/
theorem rawWeight_as_runWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ []) (r : Runs xs.length) :
    rawWeight rho e b i (decode (codeOf xs r)) =
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1))) *
        runWeight ((1 - rho) * e) xs.length r := by
  have hc : (codeOf xs r).2 ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [codeOf_tail_length] at hlen
    exact hx (List.length_eq_zero_iff.mp hlen)
  rw [rawWeight_factor rho e b i _ hc, codeOf_tail_length,
    visibleProduct_codeOf, runWeight_power, codeOf_emptyCount]

/-- Normalizing a positive-composition fiber gives precisely the product geometric law. -/
theorem conditional_gaplaw (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ []) (r : Runs xs.length)
    (ha : rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) ≠ 0) :
    rawWeight rho e b i (decode (codeOf xs r)) /
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)) *
        closure rho e ^ (xs.length + 1)) =
      gapPosterior ((1 - rho) * e) xs.length r := by
  rw [rawWeight_as_runWeight rho e b i xs hx]
  rw [mul_div_mul_left _ _ ha]
  simp only [closure, gapPosterior, div_eq_mul_inv, inv_pow, inv_inv]
  ring

/-- Literal raw weights, not an assumed recurrence, sum to the geometric closure. -/
theorem hasSum_rawWeight (rho e : ℝ) (b : ℕ → ℕ → ℝ) (i : ℕ)
    (xs : List ℕ) (hx : xs ≠ [])
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    HasSum (fun r : Runs xs.length => rawWeight rho e b i (decode (codeOf xs r)))
      (rho * (1 - rho) ^ (xs.length - 1) *
        blockProduct b i (xs.map (· + 1)) * closure rho e ^ (xs.length + 1)) := by
  obtain ⟨hs0, hs1⟩ := ratio_bounds hr0 hr1 he0 he1
  have heq : (fun r : Runs xs.length => rawWeight rho e b i (decode (codeOf xs r))) =
      fun r => (rho * (1 - rho) ^ (xs.length - 1) *
        blockProduct b i (xs.map (· + 1))) * runWeight ((1 - rho) * e) xs.length r := by
    funext r
    have hc : (codeOf xs r).2 ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      rw [codeOf_tail_length] at hlen
      exact hx (List.length_eq_zero_iff.mp hlen)
    rw [rawWeight_factor rho e b i _ hc, codeOf_tail_length,
      visibleProduct_codeOf, runWeight_power, codeOf_emptyCount]
  rw [heq]
  simpa [closure] using
    (hasSum_runWeight hs0 hs1 xs.length).mul_left
      (rho * (1 - rho) ^ (xs.length - 1) * blockProduct b i (xs.map (· + 1)))

/-- The observation with zero columns still has at least one latent segment. -/
theorem marginal_empty (rho e : ℝ) (b : ℕ → ℕ → ℝ)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b 0 = rho * e * closure rho e := by
  obtain ⟨hs0, hs1⟩ := ratio_bounds hr0 hr1 he0 he1
  have hg := (hasSum_runWeight hs0 hs1 0).mul_left (rho * e)
  change HasSum (fun z : ℕ => rho * e * ((1 - rho) * e) ^ z)
    (rho * e * ((1 - (1 - rho) * e)⁻¹ ^ (0 + 1))) at hg
  have h : HasSum (fun z : ℕ => rho * (1 - rho) ^ z * e ^ (z + 1))
      (rho * e * closure rho e) := by
    convert hg using 1
    · funext z
      simp [runWeight, pow_succ, mul_pow]
      ring
    · simp [closure]
  simpa [marginal] using h.tsum_eq

/-- Infinite latent-segmentation summation reduces to a finite positive-composition sum. -/
theorem marginal_nonempty (rho e : ℝ) (b : ℕ → ℕ → ℝ) {n : ℕ} (hn : 0 < n)
    (hr0 : 0 < rho) (hr1 : rho ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    marginal rho e b n = ∑ c : Composition n,
      rho * (1 - rho) ^ (c.length - 1) * closure rho e ^ (c.length + 1) *
        blockProduct b 0 c.blocks := by
  classical
  rw [marginal, if_neg (Nat.ne_of_gt hn)]
  apply Finset.sum_congr rfl
  intro c _
  have hx : c.blocks.map (· - 1) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_nil] at hlen
    have hpos := c.length_pos_iff.mpr hn
    change 0 < c.blocks.length at hpos
    omega
  have h := (hasSum_rawWeight rho e b 0 (c.blocks.map (· - 1)) hx
    hr0 hr1 he0 he1).tsum_eq
  simp only [List.length_map, pred_succ_blocks] at h
  rw [h]
  ring

/-- Conditional on k positive blocks, the k+1 empty runs form a normalized product law. -/
theorem hasSum_gapPosterior {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (gapPosterior s k) 1 := by
  have h := (hasSum_runWeight hs0 hs1 k).mul_left ((1 - s) ^ (k + 1))
  have hn : 1 - s ≠ 0 := by linarith
  change HasSum (fun r : Runs k => (1 - s) ^ (k + 1) * runWeight s k r) 1
  simpa only [← mul_pow, mul_inv_cancel₀ hn, one_pow] using h

/-- Unnormalized first moment of the total number of empty blocks. -/
theorem hasSum_runCount_weight {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (fun r : Runs k => (runCount k r : ℝ) * runWeight s k r)
      (((k + 1 : ℕ) : ℝ) * s * (1 - s)⁻¹ ^ (k + 2)) := by
  have hn : ‖s‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
  have hg := hasSum_geometric_of_norm_lt_one hn
  have hm : HasSum (fun z : ℕ => (z : ℝ) * s ^ z) (s * (1 - s)⁻¹ ^ 2) := by
    simpa [div_eq_mul_inv, inv_pow] using hasSum_coe_mul_geometric_of_norm_lt_one hn
  induction k with
  | zero =>
    change HasSum (fun z : ℕ => (z : ℝ) * s ^ z)
      (((0 + 1 : ℕ) : ℝ) * s * (1 - s)⁻¹ ^ (0 + 2))
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using hm
  | succ k ih =>
    have ht := hasSum_runWeight hs0 hs1 k
    have hleft := hm.mul ht (hm.summable.mul_of_nonneg ht.summable
      (fun z => mul_nonneg (Nat.cast_nonneg z) (pow_nonneg hs0 z))
      (fun r => runWeight_nonneg hs0 k r))
    have hright := hg.mul ih (hg.summable.mul_of_nonneg ih.summable
      (fun z => pow_nonneg hs0 z)
      (fun r => mul_nonneg (Nat.cast_nonneg _) (runWeight_nonneg hs0 k r)))
    change HasSum (fun r : ℕ × Runs k =>
      (((r.1 + runCount k r.2 : ℕ) : ℝ)) * (s ^ r.1 * runWeight s k r.2)) _
    convert hleft.add hright using 1
    · funext r
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    · simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      ring

/-- Exact posterior mean of the empty-block count for a fixed positive skeleton. -/
theorem hasSum_gapCount {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    HasSum (fun r : Runs k => (runCount k r : ℝ) * gapPosterior s k r)
      (((k + 1 : ℕ) : ℝ) * s / (1 - s)) := by
  have h := (hasSum_runCount_weight hs0 hs1 k).mul_left ((1 - s) ^ (k + 1))
  have hn : 1 - s ≠ 0 := by linarith
  have hcancel : (1 - s) ^ (k + 1) * (1 - s)⁻¹ ^ (k + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hn]
    simp
  convert h using 1
  · funext r
    simp only [gapPosterior]
    ring
  · symm
    calc
      (1 - s) ^ (k + 1) * (↑(k + 1) * s * (1 - s)⁻¹ ^ (k + 2)) =
          (↑(k + 1) * s * (1 - s)⁻¹) *
            ((1 - s) ^ (k + 1) * (1 - s)⁻¹ ^ (k + 1)) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
              ring
      _ = ↑(k + 1) * s / (1 - s) := by rw [hcancel]; simp [div_eq_mul_inv]

/-- An empty observation has at least one latent block: the mean is C, not s C. -/
theorem hasSum_empty_posterior_count {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun u : ℕ => ((u + 1 : ℕ) : ℝ) * ((1 - s) * s ^ u)) (1 - s)⁻¹ := by
  have hn : ‖s‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using hs1
  have hg := hasSum_geometric_of_norm_lt_one hn
  have hm := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h := (hm.add hg).mul_left (1 - s)
  have hne : 1 - s ≠ 0 := by linarith
  convert h using 1
  · funext u
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  · field_simp [hne]
    ring

/-- Normalized finite weights have total mass one. -/
theorem normalized_weights_sum {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : (∑ a, w a) ≠ 0) : (∑ a, w a / ∑ b, w b) = 1 := by
  rw [← Finset.sum_div, div_self hw]

/-- The finite posterior mean is the ratio of its first moment to its mass. -/
theorem posterior_mean_ratio {α : Type*} [Fintype α] (w f : α → ℝ) :
    average (fun a => w a / ∑ b, w b) f =
      (∑ a, w a * f a) / ∑ b, w b := by
  simp only [average, div_mul_eq_mul_div]
  rw [Finset.sum_div]

/-- Mixing the exact conditional means over the finite visible posterior. -/
theorem total_blocks_mean {α : Type*} [Fintype α] (p : α → ℝ) (k : α → ℕ)
    (s : ℝ) (hs : s < 1) (hp : ∑ a, p a = 1) :
    average p (fun a => (k a : ℝ) + ((k a : ℝ) + 1) * s / (1 - s)) =
      (average p (fun a => (k a : ℝ)) + s) / (1 - s) := by
  have hn : 1 - s ≠ 0 := by linarith
  have hpoint (a : α) : (k a : ℝ) + ((k a : ℝ) + 1) * s / (1 - s) =
      ((k a : ℝ) + s) / (1 - s) := by field_simp; ring
  simp_rw [average, hpoint, ← mul_div_assoc, mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]

end GeoPIPMarginal
