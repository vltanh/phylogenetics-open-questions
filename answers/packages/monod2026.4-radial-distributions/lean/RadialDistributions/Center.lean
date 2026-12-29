import RadialDistributions.Histories

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace RadialDistributions

theorem shellWeight_nonneg (p b r : ℝ) (hp : 0 ≤ p) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 ≤ shellWeight p b r := by
  unfold shellWeight radialKernel
  positivity

/-- Dominated convergence with geometric hypotheses on actual ball volumes. -/
theorem ballIntegral_deep_limit (d : ℕ) (p b δ C c : ℝ)
    (hp : 0 < p) (hb : 0 < b) (hδ : 0 < δ)
    (V : ℝ → ℝ → ℝ)
    (hmeas : ∀ t, 0 ≤ t → AEStronglyMeasurable
      (fun r => shellWeight p b r * V t r) (volume.restrict (Ioi (0 : ℝ))))
    (hbound : ∀ t, 0 ≤ t → ∀ r, 0 < r → 0 ≤ V t r ∧ V t r ≤ C * r ^ d)
    (hlocal : ∀ t, 0 ≤ t → ∀ r, 0 < r → r < t * δ → V t r = c * r ^ d) :
    Tendsto (fun t => ballIntegral p b (V t)) atTop (𝓝 (c * gammaScale d p b)) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hlimit (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t => shellWeight p b r * V t r) atTop
        (𝓝 (c * (shellWeight p b r * r ^ d))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (max 0 (r / δ + 1))] with t ht
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htd : r < t * δ := by
      have ht1 := le_trans (le_max_right 0 (r / δ + 1)) ht
      have he : r / δ * δ = r := div_mul_cancel₀ r hδ.ne'
      have hm := mul_le_mul_of_nonneg_right ht1 hδ.le
      nlinarith
    rw [hlocal t ht0 r hr htd]
    ring
  have hint : Integrable (fun r => C * (shellWeight p b r * r ^ d)) ν :=
    (shell_power_integrable d p b hp hb).const_mul C
  have hD := tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (F := fun t r => shellWeight p b r * V t r)
    (f := fun r => c * (shellWeight p b r * r ^ d))
    (fun r => C * (shellWeight p b r * r ^ d))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hmeas t ht)
    (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hv := hbound t ht r hr
      have hw := shellWeight_nonneg p b r hp.le hb.le hr.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hv.1)]
      calc
        shellWeight p b r * V t r ≤ shellWeight p b r * (C * r ^ d) :=
          mul_le_mul_of_nonneg_left hv.2 hw
        _ = C * (shellWeight p b r * r ^ d) := by ring)
    hint
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hlimit r hr)
  have hval : (∫ r, c * (shellWeight p b r * r ^ d) ∂ν) = c * gammaScale d p b := by
    rw [integral_const_mul]
    exact congrArg (fun z => c * z) (shell_power_integral d p b hp hb)
  rw [hval] at hD
  exact hD

theorem fan_ball_monotone {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} (rank : J → E → Fin (d + 1)) (a : E → ℝ) :
    Monotone (fanBallVolume rank a) := by
  intro r s hrs
  unfold fanBallVolume
  apply Finset.sum_le_sum
  intro j _
  apply measure_mono
  rintro x ⟨hx, hd⟩
  exact ⟨hx, hd.trans hrs⟩

theorem fan_ball_finite {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (a : E → ℝ) (r : ℝ) :
    fanBallVolume rank a r ≠ ⊤ := by
  have hm := fan_ball_monotone rank a (le_max_left r 0)
  have hb := fan_ball_volume_bound rank hsurj a (max r 0) (le_max_right _ _)
  exact ne_top_of_le_ne_top (by finiteness) (hm.trans hb)

theorem fan_ball_real_bound {J E : Type*} [Fintype J] [Fintype E] [Nonempty E]
    {d : ℕ} [NeZero d] (rank : J → E → Fin (d + 1))
    (hsurj : ∀ j, Function.Surjective (rank j)) (a : E → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    (fanBallVolume rank a r).toReal ≤
      ((Fintype.card J : ℝ) * ((d : ℝ) + 1) * (2 : ℝ) ^ d) * r ^ d := by
  have h := ENNReal.toReal_mono (by finiteness)
    (fan_ball_volume_bound rank hsurj a r hr)
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_add (a := (d : ℝ≥0∞)) (b := 1) (by finiteness) (by finiteness),
    ENNReal.toReal_natCast,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r),
    mul_pow, mul_assoc] using h

theorem scaled_levels_separated {d : ℕ} (x : Fin d → ℝ) (δ t : ℝ)
    (hsep : Separated (levels x) δ) (ht : 0 ≤ t) :
    Separated (levels (fun i => t * x i)) (t * δ) := by
  have heq : levels (fun i => t * x i) = fun i => t * levels x i := by
    funext i
    cases i using Fin.cases <;> simp [levels]
  intro i j hij
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (hsep i j hij) ht
  nlinarith

/-- All finite ranked-coordinate fans with distinct surjective patterns satisfy the
same resolved-center limit. The ultrametric fan is its classical partition-lattice instance. -/
theorem fan_center_limit {J E : Type*} [Fintype J] [DecidableEq J]
    [Fintype E] [Nonempty E] {d : ℕ} [NeZero d]
    (rank : J → E → Fin (d + 1)) (hinj : Function.Injective rank)
    (hsurj : ∀ j, Function.Surjective (rank j)) (j : J)
    (x : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hsep : Separated (levels x) δ)
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b) :
    Tendsto (fun t => fanNormalizer rank p b
      (embed (rank j) (levels (fun i => t * x i)))) atTop
      (𝓝 (deepNormalizer d p b)) := by
  let a : ℝ → E → ℝ := fun t => embed (rank j) (levels (fun i => t * x i))
  let V : ℝ → ℝ → ℝ := fun t r => (fanBallVolume rank (a t) r).toReal
  apply ballIntegral_deep_limit d p b δ
    ((Fintype.card J : ℝ) * ((d : ℝ) + 1) * (2 : ℝ) ^ d) ((d : ℝ) + 1)
    hp hb hδ V
  · intro t _
    have hv : Monotone (V t) := by
      intro r s hrs
      exact ENNReal.toReal_mono (fan_ball_finite rank hsurj (a t) s)
        (fan_ball_monotone rank (a t) hrs)
    have hw : Measurable (shellWeight p b) := by
      unfold shellWeight radialKernel
      fun_prop
    exact (hw.mul hv.measurable).aestronglyMeasurable
  · intro t _ r hr
    exact ⟨ENNReal.toReal_nonneg, fan_ball_real_bound rank hsurj (a t) r hr.le⟩
  · intro t ht r hr hrt
    have he := fan_deep_ball_volume rank hinj hsurj j (fun i => t * x i)
      (t * δ) r (scaled_levels_separated x δ t hsep ht) hr.le hrt
    have htoreal := congrArg ENNReal.toReal he
    simpa [V, a, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le] using htoreal

end RadialDistributions
