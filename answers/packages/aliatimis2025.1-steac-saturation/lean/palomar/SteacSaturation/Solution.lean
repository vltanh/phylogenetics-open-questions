import SteacSaturation.Defs

set_option autoImplicit false

open scoped BigOperators

namespace SteacSaturationChallenge

open SteacSaturation

/-- On every admissible count the grid-floor estimator agrees with the literal JC rule. -/
theorem cap_agrees (r : ℝ) (K n : ℕ) (hK : 0 < K) (finite : ¬ saturated K n) :
    capped r K n = -Real.log (1 - 4 * (n : ℝ) / (3 * (K : ℝ))) / (2 * r) := by
  have gap : (1:ℝ) + 4 * n ≤ 3 * (K:ℝ) := by
    exact_mod_cast (show 1 + 4 * n ≤ 3 * K by unfold saturated at finite; omega)
  have h : 1 / (3 * (K:ℝ)) ≤ 1 - 4 * (n:ℝ) / (3 * K) := by
    field_simp
    linarith
  unfold capped
  rw [max_eq_right h]

/-- The clipping correction at one site is a positive rescaling of the mismatch count. -/
theorem one_site_cap (r : ℝ) (_hr : 0 < r) (n : ℕ) (h : n ≤ 1) :
    capped r 1 n = (n : ℝ) * (Real.log 3 / (2*r)) := by
  interval_cases n <;> norm_num [capped, Real.log_div, max_def]

/-- The scalar marginal saturation constant for an exponential root waiting time. -/
theorem pair_tail_limit (c r t : ℝ) (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun K : ℕ => (K : ℝ) ^ beta c r * pairOfExponentialAge K c r t)
      Filter.atTop (nhds (pairConstant c r t)) := by
  sorry

/-- The number of loci eligible for averaging is controlled by the usual rare-event limit. -/
theorem all_finite_limit (p : ℕ → ℝ) (m : ℕ → ℕ) (rateLimit : ℝ)
    (hprob : ∀ k, 0 ≤ p k ∧ p k < 1)
    (small : Filter.Tendsto p Filter.atTop (nhds 0))
    (productLimit : Filter.Tendsto (fun k => (m k : ℝ) * p k) Filter.atTop (nhds rateLimit)) :
    Filter.Tendsto (fun k => (1 - p k) ^ (m k))
      Filter.atTop (nhds (Real.exp (-rateLimit))) := by
  have pos (k : ℕ) := sub_pos.mpr (hprob k).2
  have lower : Filter.Tendsto (fun k => -((m k : ℝ) * p k) / (1 - p k))
      Filter.atTop (nhds (-rateLimit)) := by
    simpa using! productLimit.neg.div (tendsto_const_nhds.sub small) (show (1:ℝ) - 0 ≠ 0 by norm_num)
  have ht : Filter.Tendsto (fun k => (m k : ℝ) * Real.log (1 - p k))
      Filter.atTop (nhds (-rateLimit)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower productLimit.neg
    · intro k
      calc
        _ = (m k : ℝ) * (1 - (1 - p k)⁻¹) := by
          have hp := pos k
          field_simp
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (pos k)) (by positivity)
    · intro k
      calc
        _ ≤ (m k : ℝ) * (1 - p k - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (pos k)) (by positivity)
        _ = _ := by ring
  refine ht.rexp.congr' (Filter.Eventually.of_forall fun k => ?_)
  simp only [Real.exp_natCast_mul, Real.exp_log (pos k)]

/-- Whole-locus retention is invariant under the exchange of labels B and C. -/
theorem retention_swap (K : ℕ) (n : Categories) :
    keep K n.toCounts ↔ keep K n.swap.toCounts := by
  simp [keep, saturated, Fin.forall_fin_succ, Categories.toCounts, Categories.swap]
  omega

private theorem gap_pos (n : Categories) (K : ℕ) (r : ℝ)
    (hK : 0 < K) (hk : keep K n.toCounts) (hr : 0 < r) (h : n.ac < n.ab) :
    0 < gap r K n := by
  have diff : n.toCounts 0 < n.toCounts 1 := by simp [Categories.toCounts,h]
  have top : 4 * (n.toCounts 1 : ℝ) < 3 * (K : ℝ) :=
    by exact_mod_cast Nat.lt_of_not_ge (show ¬3*K ≤ 4*(n.toCounts 1) from hk 1)
  have order : 4 * (n.toCounts 0 : ℝ) < 4 * (n.toCounts 1 : ℝ) :=
    by exact_mod_cast Nat.mul_lt_mul_of_pos_left diff (show 0 < 4 by decide)
  have den : (0:ℝ) < 3 * K := by positivity
  unfold gap
  rw [cap_agrees r K _ hK (hk 1),cap_agrees r K _ hK (hk 0)]
  exact sub_pos.mpr (div_lt_div_of_pos_right
    (neg_lt_neg (Real.log_lt_log
      (sub_pos.mpr ((div_lt_one den).mpr top))
      (sub_lt_sub_left (div_lt_div_of_pos_right order den) 1))) (by positivity))

private theorem weight_pos (n : Categories) (u v : ℝ)
    (hv : 0 < v) (ordered : v < u) (h : n.ac < n.ab) :
    0 < orderedWeight u v n - orderedWeight u v n.swap := by
  have hu := hv.trans ordered
  rw [sub_pos]
  simp only [orderedWeight, Categories.swap]
  have eq := Nat.add_sub_of_le h.le
  calc
    _ = u ^ n.ac * v ^ n.ac * v ^ (n.ab - n.ac) := by rw [mul_assoc, ←pow_add, eq]
    _ < u ^ n.ac * v ^ n.ac * u ^ (n.ab - n.ac) :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ordered hv.le (by omega)) (by positivity)
    _ = _ := by rw [mul_right_comm, ←pow_add, eq]

/-- On each kept pair of swapped alignments, the likelihood-weighted gap is nonnegative. -/
theorem ordered_trio_gap (n : Categories) (K : ℕ) (u v r : ℝ)
    (hK : 0 < K) (keepBoth : keep K n.toCounts)
    (hr : 0 < r) (hv : 0 < v) (ordered : v < u) :
    0 ≤ gap r K n * (orderedWeight u v n - orderedWeight u v n.swap) := by
  rcases lt_trichotomy n.ac n.ab with h|h|h
  · exact (mul_pos (gap_pos n K r hK keepBoth hr h) (weight_pos n u v hv ordered h)).le
  · simp [orderedWeight, Categories.swap, h]
  · have hs : n.swap.ac < n.swap.ab := h
    have gp := gap_pos n.swap K r hK ((retention_swap K n).mp keepBoth) hr hs
    have wp := weight_pos n.swap u v hv ordered hs
    simp [gap, Categories.toCounts, Categories.swap] at gp
    simp only [orderedWeight, Categories.swap] at wp
    simp [gap, Categories.toCounts, Categories.swap,orderedWeight]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- An AB-only equality site among constant sites gives a strict surviving contribution. -/
theorem strict_trio_witness (K : ℕ) (u v r : ℝ) (hK : 2 ≤ K)
    (hr : 0 < r) (hv : 0 < v) (ordered : v < u) :
    let n : Categories := ⟨K-1, 1, 0, 0, 0⟩
    keep K n.toCounts ∧
      0 < gap r K n * (orderedWeight u v n - orderedWeight u v n.swap) := by
  let n : Categories := ⟨K-1,1,0,0,0⟩
  have hk : keep K n.toCounts := by
    intro i
    fin_cases i <;> simp [n, Categories.toCounts,saturated] <;> omega
  exact ⟨hk, mul_pos (gap_pos n K r (by omega) hk hr (show 0 < 1 by decide))
    (weight_pos n u v hv ordered (show 0 < 1 by decide))⟩

end SteacSaturationChallenge
