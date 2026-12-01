import CompleteHistory.Asymptotics

/-!
Limit consequences of the finite complete-history accuracy bounds.
Source-reviewed draft only: no compilation or kernel replay has been performed.
-/

namespace CompleteHistory

open Filter
open scoped Topology

noncomputable section

/-- Sharp logarithmic critical window, allowing any index filter and leaf counts. -/
theorem accuracy_log_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => Real.log (accuracy (p i) (k i))) l (𝓝 (-5 * lam)) := by
  have hsmall : ∀ᶠ i in l, p i < 1 / 10 :=
    hp0.eventually_lt_const (by norm_num)
  have hthird : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 3) l (𝓝 0) := by
    simpa only [mul_assoc, ← pow_succ, mul_zero] using hscale.mul hp0
  have herr : Tendsto
      (fun i => 20 * ((k i : ℝ) + 1) * (p i) ^ 3 + 3 * p i) l (𝓝 0) := by
    simpa only [mul_assoc, mul_zero, zero_add] using
      (hthird.const_mul 20).add (hp0.const_mul 3)
  have hmain : Tendsto
      (fun i => -5 * ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 (-5 * lam)) := by
    simpa only [mul_assoc] using hscale.const_mul (-5)
  have hlo := hmain.sub herr
  have hhi := hmain.add herr
  simp only [sub_zero] at hlo
  simp only [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [hsmall] with i hi
    have hb := (abs_le.mp (accuracy_log_error (p i) (hp i) hi.le (k i))).1
    linarith
  · filter_upwards [hsmall] with i hi
    have hb := (abs_le.mp (accuracy_log_error (p i) (hp i) hi.le (k i))).2
    linarith

/-- The complete finite critical window has the sharp constant five. -/
theorem accuracy_critical_window {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (lam : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp0 : Tendsto p l (𝓝 0))
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 lam)) :
    Tendsto (fun i => accuracy (p i) (k i)) l (𝓝 (Real.exp (-5 * lam))) := by
  have hlog := accuracy_log_critical_window p k lam hp hp0 hscale
  have hexp := (Real.continuous_exp.tendsto (-5 * lam)).comp hlog
  have hsmall : ∀ᶠ i in l, p i < 1 / 2 :=
    hp0.eventually_lt_const (by norm_num)
  apply Filter.Tendsto.congr' (f₁ := fun i => Real.exp (Real.log (accuracy (p i) (k i))))
      (f₂ := fun i => accuracy (p i) (k i)) ?_ hexp
  filter_upwards [hsmall] with i hi
  exact Real.exp_log (accuracy_positive (p i) (hp i) hi.le (k i))

/-- A vanishing leaf-count scale itself forces vanishing flip probability. -/
theorem flip_tends_zero_of_scale {ι : Type*} {l : Filter ι}
    (p : ι → ℝ) (k : ι → ℕ) (hp : ∀ i, 0 ≤ p i)
    (hscale : Tendsto (fun i => ((k i : ℝ) + 1) * (p i) ^ 2) l (𝓝 0)) :
    Tendsto p l (𝓝 0) := by
  have hsq : Tendsto (fun i => (p i) ^ 2) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    · intro i
      exact sq_nonneg (p i)
    · intro i
      nlinarith [mul_nonneg (Nat.cast_nonneg (k i) : 0 ≤ (k i : ℝ))
        (sq_nonneg (p i))]
  have hsqrt := hsq.sqrt
  have heq : (fun i => Real.sqrt ((p i) ^ 2)) = p := by
    funext i
    exact Real.sqrt_sq (hp i)
  rw [heq, Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- Consistency for any varying topology and homogeneous parameter sequence.
The recurrence index `n` means that the tree has `n + 1` observed leaves. -/
theorem accuracy_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 1) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  constructor
  · intro hsuccess
    have hlog : Tendsto (fun n => Real.log (accuracy (p n) n)) atTop (𝓝 0) := by
      simpa only [Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hsuccess
    have hupper : Tendsto (fun n => -2 * Real.log (accuracy (p n) n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlog.const_mul (-2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · exact Eventually.of_forall (fun n =>
        mul_nonneg (by positivity) (sq_nonneg (p n)))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have hu := accuracy_global_log_upper (p n) (hp n) (hpHalf n) n
      have hprod : 0 ≤ ((n : ℝ) - 1) * (p n) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg (p n))
      nlinarith [sq_nonneg (p n)]
  · intro hscale
    have hp0 := flip_tends_zero_of_scale p (fun n => n) hp hscale
    simpa only [mul_zero, Real.exp_zero] using
      accuracy_critical_window p (fun n => n) 0 hp hp0 hscale

/-- Above the critical scale the success probability vanishes, without a
separate assumption that the flip probability tends to zero. -/
theorem accuracy_tends_zero_of_scale_top (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (hscale : Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) := by
  have hhalf : Tendsto
      (fun n => (((n : ℝ) + 1) * (p n) ^ 2) * (1 / 2)) atTop atTop :=
    hscale.atTop_mul_const (by norm_num)
  have hmain : Tendsto (fun n => (n : ℝ) * (p n) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 1 by linarith) (sq_nonneg (p n))]
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmain
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
  · intro n
    exact (accuracy_positive (p n) (hp n) (hpHalf n) n).le
  · intro n
    apply le_trans (accuracy_global_upper (p n) (hp n) (hpHalf n) n)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (sq_nonneg (p n))]

/-- A complementary global logarithmic bound needed for the converse. -/
theorem accuracy_global_log_lower (p : ℝ) (hp : 0 ≤ p)
    (hpHalf : p ≤ 1 / 2) (k : ℕ) :
    -2 * p - 10 * (k : ℝ) * p ^ 2 ≤ Real.log (accuracy p k) := by
  have hR := root_positive p hp hpHalf
  have hq : 0 < 1 - p := by linarith
  have hr := root_bounds p hp hpHalf
  have hhalf : (1 / 2 : ℝ) ≤ root p := by linarith [hr.1]
  have hgap := (root_global_gap p hp hpHalf).2
  have hprodR : 1 ≤ (1 + 10 * p ^ 2) * root p := by
    have hm := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 10 * p ^ 2 by positivity)
    nlinarith
  have hinvR : (root p)⁻¹ ≤ 1 + 10 * p ^ 2 := by
    simpa only [one_div] using (div_le_iff₀ hR).2 hprodR
  have hlogR := Real.one_sub_inv_le_log_of_pos hR
  have hlowerR : -10 * p ^ 2 ≤ Real.log (root p) := by linarith
  have hprodQ : 1 ≤ (1 + 2 * p) * (1 - p) := by
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - 2 * p by linarith)]
  have hinvQ : (1 - p)⁻¹ ≤ 1 + 2 * p := by
    simpa only [one_div] using (div_le_iff₀ hq).2 hprodQ
  have hlogQ := Real.one_sub_inv_le_log_of_pos hq
  have hlowerQ : -2 * p ≤ Real.log (1 - p) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlowerR (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
  have ha := (accuracy_log_bounds p hp hpHalf k).1
  nlinarith

/-- Exact vanishing criterion for all homogeneous parameter sequences in the
CFN range, without an additional small-probability assumption. -/
theorem accuracy_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 0) ↔
      Tendsto (fun n => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  constructor
  · intro hzero
    have hpos : ∀ᶠ n in atTop, 0 < accuracy (p n) n :=
      Eventually.of_forall (fun n => accuracy_positive (p n) (hp n) (hpHalf n) n)
    have hzeroPos : Tendsto (fun n => accuracy (p n) n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hzeroPos
    have hnegative : Tendsto (fun n => -Real.log (accuracy (p n) n)) atTop atTop :=
      tendsto_neg_atBot_atTop.comp hlog
    have hshift : Tendsto (fun n => -Real.log (accuracy (p n) n) - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) hnegative
    have hdiv : Tendsto
        (fun n => (-Real.log (accuracy (p n) n) - 1) / 10) atTop atTop :=
      hshift.atTop_div_const (by norm_num)
    apply tendsto_atTop_mono (fun n => ?_) hdiv
    have hl := accuracy_global_log_lower (p n) (hp n) (hpHalf n) n
    have hb := hpHalf n
    nlinarith [sq_nonneg (p n)]
  · exact accuracy_tends_zero_of_scale_top p hp hpHalf

end
end CompleteHistory
