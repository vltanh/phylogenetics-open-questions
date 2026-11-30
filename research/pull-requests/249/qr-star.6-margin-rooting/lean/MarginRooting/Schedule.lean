import MarginRooting.Main

open scoped BigOperators Topology
open MeasureTheory Filter

namespace MarginRooting

/-- The concrete confidence schedule remains strictly between zero and one. -/
theorem polynomial_confidence_valid {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (m : ℕ) :
    0 < δ / ((m : ℝ) + 1) ^ 2 ∧ δ / ((m : ℝ) + 1) ^ 2 < 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 0 < ((m : ℝ) + 1) ^ 2 := by positivity
  have hden₁ : 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
  exact ⟨div_pos hδ hden, (div_lt_one hden).mpr (hδ₁.trans_le hden₁)⟩

theorem polynomial_confidence_vanishes (δ : ℝ) :
    Tendsto (fun m : ℕ => δ / ((m : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono _ hnat
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [sq_nonneg (m : ℝ)]
  exact tendsto_const_nhds.div_atTop hden

/-- The radius for the actual default schedule vanishes; no rate hypothesis is assumed. -/
theorem polynomial_confidence_radius_vanishes (qcount : ℕ) (hq : 0 < qcount)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ => confidenceRadius qcount m (δ / ((m : ℝ) + 1) ^ 2))
      atTop (𝓝 0) := by
  have hqR : (0 : ℝ) < qcount := Nat.cast_pos.mpr hq
  have hnat : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hshift : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop_mono _ hnat
    intro m
    linarith
  have htwice : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ hnat
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hconstant : Tendsto
      (fun m : ℕ => Real.log (30 * (qcount : ℝ) / δ) / (2 * (m : ℝ)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop htwice
  have hlog : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1) / (m : ℝ))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero).comp hshift
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using h
  have hsum : Tendsto (fun m : ℕ =>
      Real.log (30 * (qcount : ℝ) / δ) / (2 * (m : ℝ)) +
      Real.log ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_add] using hconstant.add hlog
  have hbase : Tendsto (fun m : ℕ =>
      Real.log (30 * (qcount : ℝ) / (δ / ((m : ℝ) + 1) ^ 2)) / (2 * (m : ℝ)))
      atTop (𝓝 0) := by
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hshiftR : 0 < (m : ℝ) + 1 := by positivity
    have hcoef : 0 < 30 * (qcount : ℝ) / δ := by positivity
    have harg : 30 * (qcount : ℝ) / (δ / ((m : ℝ) + 1) ^ 2) =
        (30 * (qcount : ℝ) / δ) * ((m : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hδ, ne_of_gt hshiftR]
      <;> ring
    rw [harg, Real.log_mul (ne_of_gt hcoef) (pow_ne_zero 2 (ne_of_gt hshiftR)), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    field_simp [ne_of_gt hmR]
    <;> ring
  simpa only [confidenceRadius, Real.sqrt_zero] using hbase.sqrt

variable {Γ E Q : Type*} [MeasurableSpace Γ] [Fintype Q] [Nonempty Q]

/-- The reference implementation's concrete calibration is statistically consistent. -/
theorem iid_root_consistent_polynomial (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r
        (5 * confidenceRadius (Fintype.card Q) m (δ / ((m : ℝ) + 1) ^ 2)) F m w})
      atTop (𝓝 0) := by
  exact iid_root_consistent ν F hF hbounded view hid r hp hg
    (fun m => δ / ((m : ℝ) + 1) ^ 2)
    (fun m => polynomial_confidence_valid hδ hδ₁ m)
    (polynomial_confidence_vanishes δ)
    (polynomial_confidence_radius_vanishes (Fintype.card Q) Fintype.card_pos hδ)

end MarginRooting
