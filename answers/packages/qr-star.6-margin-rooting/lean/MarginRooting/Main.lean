import MarginRooting.Concentration

open scoped BigOperators
open MeasureTheory Filter
open scoped Topology

namespace MarginRooting

theorem confidence_radius_facts (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    0 < confidenceRadius qcount m δ ∧
      2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2 =
        Real.log (30 * (qcount : ℝ) / δ) ∧
      30 * (qcount : ℝ) * Real.exp
        (-2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2) = δ := by
  have hqR : (0 : ℝ) < qcount := Nat.cast_pos.mpr hq
  have hq₁ : (1 : ℝ) ≤ qcount := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have harg : 1 < 30 * (qcount : ℝ) / δ := by
    apply (lt_div_iff₀ hδ).mpr
    nlinarith
  have harg₀ : 0 < 30 * (qcount : ℝ) / δ := by positivity
  have hlog : 0 < Real.log (30 * (qcount : ℝ) / δ) := Real.log_pos harg
  have hrad : 0 < confidenceRadius qcount m δ := by
    unfold confidenceRadius
    exact Real.sqrt_pos.mpr (div_pos hlog (by positivity))
  have hsquare : confidenceRadius qcount m δ ^ 2 =
      Real.log (30 * (qcount : ℝ) / δ) / (2 * (m : ℝ)) := by
    unfold confidenceRadius
    exact Real.sq_sqrt (by positivity)
  have hscale : 2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2 =
      Real.log (30 * (qcount : ℝ) / δ) := by
    rw [hsquare]
    field_simp [ne_of_gt hmR]
    <;> ring
  refine ⟨hrad, hscale, ?_⟩
  have hexponent : -2 * (m : ℝ) * confidenceRadius qcount m δ ^ 2 =
      -Real.log (30 * (qcount : ℝ) / δ) := by linarith
  rw [hexponent, Real.exp_neg, Real.exp_log harg₀]
  field_simp [ne_of_gt hqR, ne_of_gt hδ]
  <;> ring

/-- The explicit sample budget forces the chosen margin below the population gap. -/
theorem confidence_margin_le_gap (qcount m : ℕ) (hq : 0 < qcount) (hm : 0 < m)
    {δ g c : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) (hg : 0 < g) (hc : 0 ≤ c)
    (hbudget : c ^ 2 * Real.log (30 * (qcount : ℝ) / δ) / (2 * g ^ 2) ≤ (m : ℝ)) :
    c * confidenceRadius qcount m δ ≤ g := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrad := confidence_radius_facts qcount m hq hm hδ hδ₁
  have hbudget' := (div_le_iff₀ (show 0 < 2 * g ^ 2 by positivity)).mp hbudget
  have hsq : (c * confidenceRadius qcount m δ) ^ 2 ≤ g ^ 2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * (m : ℝ) by positivity)).mp
    calc
      2 * (m : ℝ) * (c * confidenceRadius qcount m δ) ^ 2 =
          c ^ 2 * Real.log (30 * (qcount : ℝ) / δ) := by
        rw [← hrad.2.1]
        ring
      _ ≤ (m : ℝ) * (2 * g ^ 2) := hbudget'
      _ = 2 * (m : ℝ) * g ^ 2 := by ring
  exact (sq_le_sq₀ (mul_nonneg hc hrad.1.le) hg.le).mp hsq

variable {Γ E Q : Type*} [MeasurableSpace Γ] [Fintype Q] [Nonempty Q]

/-- Fully explicit finite-sample guarantee for any margin multiplier greater than four. -/
theorem iid_root_confidence (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ c : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1) (hc : 4 < c)
    (m : ℕ) (hm : 0 < m)
    (hbudget : c ^ 2 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (c * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  have hrad := confidence_radius_facts (Fintype.card Q) m hq hm hδ hδ₁
  have hmargin := confidence_margin_le_gap (Fintype.card Q) m hq hm hδ hδ₁ hg
    (show 0 ≤ c by linarith) hbudget
  have hstrict : 4 * confidenceRadius (Fintype.card Q) m δ <
      c * confidenceRadius (Fintype.card Q) m δ :=
    mul_lt_mul_of_pos_right hc hrad.1
  have hprob := iid_root_failure_bound ν F hF hbounded view hid r hp
    hrad.1.le hstrict hmargin m hm
  rwa [hrad.2.2] at hprob

/-- The default implementation uses multiplier five and sample constant twenty-five. -/
theorem iid_root_confidence_five (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g δ : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (hδ : 0 < δ) (hδ₁ : δ < 1)
    (m : ℕ) (hm : 0 < m)
    (hbudget : 25 * Real.log (30 * (Fintype.card Q : ℝ) / δ) /
      (2 * g ^ 2) ≤ (m : ℝ)) :
    (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m δ) F m w} ≤ δ := by
  apply iid_root_confidence ν F hF hbounded view hid r hp hg hδ hδ₁ (by norm_num) m hm
  simpa only [show (5 : ℝ) ^ 2 = 25 by norm_num] using hbudget

/-- Statistical consistency for every vanishing confidence schedule whose radius
also vanishes. The hypotheses concern only two deterministic scalar sequences;
the conclusion is the actual product-measure failure probability. -/
theorem iid_root_consistent (ν : Measure Γ) [IsProbabilityMeasure ν]
    (F : Q → Outcome → Γ → ℝ) (hF : ∀ q i, Measurable (F q i))
    (hbounded : ∀ q i x, F q i x ∈ Set.Icc (0 : ℝ) 1)
    (view : E → Q → Root) (hid : RootIdentifying view) (r : E)
    {g : ℝ} (hp : ∀ q, Population (view r q) (populationFrequencies ν F q) g)
    (hg : 0 < g) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m ∧ δ m < 1)
    (hδzero : Tendsto δ atTop (𝓝 0))
    (hradius : Tendsto
      (fun m => confidenceRadius (Fintype.card Q) m (δ m)) atTop (𝓝 0)) :
    Tendsto (fun m => (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m (δ m)) F m w})
      atTop (𝓝 0) := by
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  have hfive : Tendsto (fun m => 5 * confidenceRadius (Fintype.card Q) m (δ m))
      atTop (𝓝 (0 : ℝ)) := by simpa using hradius.const_mul 5
  have hsmall : ∀ᶠ m in atTop, 5 * confidenceRadius (Fintype.card Q) m (δ m) < g :=
    (tendsto_order.mp hfive).2 g hg
  have hupper : ∀ᶠ m in atTop, (iidMeasure ν m).real
      {w | RootFailure view r (5 * confidenceRadius (Fintype.card Q) m (δ m)) F m w} ≤ δ m := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with m hm hmargin
    have hrad := confidence_radius_facts (Fintype.card Q) m hq hm (hδ m).1 (hδ m).2
    have hstrict : 4 * confidenceRadius (Fintype.card Q) m (δ m) <
        5 * confidenceRadius (Fintype.card Q) m (δ m) := by linarith [hrad.1]
    have hprob := iid_root_failure_bound ν F hF hbounded view hid r hp
      hrad.1.le hstrict hmargin.le m hm
    rwa [hrad.2.2] at hprob
  exact squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) hupper hδzero

end MarginRooting
