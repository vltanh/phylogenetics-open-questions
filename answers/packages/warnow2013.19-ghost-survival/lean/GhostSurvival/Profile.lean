module
public import GhostSurvival.Model

@[expose] public noncomputable section
namespace GhostSurvivalProof
open MeasureTheory Filter Topology Set

private lemma bounded_cap (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ → ℝ)
    (b t : ℝ) (old : ∀ᵐ g ∂μ, b < g) (meas : Measurable x)
    (inc : StrictMonoOn x (Ici b)) (ht : b ≤ t) :
    Integrable (fun g => x (min t g)) μ := by
  apply (integrable_const (|x b| + |x t|)).mono'
    (meas.comp (measurable_const.min measurable_id)).aestronglyMeasurable
  filter_upwards [old] with g hg
  rw [Real.norm_eq_abs,abs_le]
  have h : min t g ∈ Ici b := le_min ht hg.le
  constructor
  · exact le_trans (by linarith [neg_abs_le (x b),abs_nonneg (x t)])
      (inc.monotoneOn (show b ∈ Ici b from le_rfl) h (show b ≤ min t g from h))
  exact le_trans (inc.monotoneOn h (show t ∈ Ici b from ht) (min_le_left t g))
    (by linarith [abs_nonneg (x b), le_abs_self (x t)])

/-- Right slopes in the transformed clock recover the strict tail, including at an atom. -/
theorem profile_tail (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ → ℝ)
    (b t : ℝ) (old : ∀ᵐ g ∂μ, b < g) (meas : Measurable x)
    (inc : StrictMonoOn x (Ici b)) (ht : b ≤ t) :
    Tendsto (fun s => ((∫ g, x (min s g) ∂μ) - (∫ g, x (min t g) ∂μ)) / (x s - x t))
      (𝓝[>] t) (𝓝 (μ.real (Ioi t))) := by
  let F (s g : ℝ) := (x (min s g) - x (min t g)) / (x s - x t)
  let f : ℝ → ℝ := (Ioi t).indicator 1
  have limit : Tendsto (fun s => ∫ g, F s g ∂μ) (𝓝[>] t) (𝓝 (∫ g, f g ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun s =>
        (((meas.comp (measurable_const.min measurable_id)).sub
          (meas.comp (measurable_const.min measurable_id))).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change t < s at hs
      have h := inc ht (ht.trans hs.le) hs
      filter_upwards [old] with g hg
      unfold F
      rw [Real.norm_eq_abs,abs_le]
      rcases le_or_gt g t with hg'|hg'
      · simp [min_eq_right hg',min_eq_right (hg'.trans hs.le)]
      have low : t ≤ min s g := le_min hs.le hg'.le
      have hm := inc.monotoneOn ht (ht.trans low) low
      have hu := inc.monotoneOn (ht.trans low) (ht.trans hs.le) (min_le_left s g)
      rw [min_eq_left hg'.le]
      exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith),
        (div_le_iff₀ (sub_pos.mpr h)).mpr (by linarith)⟩
    · exact integrable_const _
    · apply Eventually.of_forall
      intro g
      apply EventuallyEq.tendsto
      rcases le_or_gt g t with hg|hg
      · filter_upwards [self_mem_nhdsWithin] with s hs
        change t < s at hs
        simp [F,f,min_eq_right hg,min_eq_right (hg.trans hs.le),not_lt.mpr hg]
      filter_upwards [Ioo_mem_nhdsGT hg] with s hs
      have h := inc ht (ht.trans hs.1.le) hs.1
      simp [F,f,hg,min_eq_left hs.2.le,min_eq_left hg.le,sub_ne_zero.mpr h.ne']
  unfold f at limit
  rw [integral_indicator_one measurableSet_Ioi] at limit
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change t < s at hs
  unfold F
  rw [integral_div,integral_sub (bounded_cap μ x b s old meas inc (ht.trans hs.le))
    (bounded_cap μ x b t old meas inc ht)]

/-- A finite measure on ages beyond the root is determined by its centered profile. -/
theorem general_profile_injective (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : ℝ → ℝ) (b : ℝ) (old : ∀ᵐ g ∂μ, b < g) (old' : ∀ᵐ g ∂ν, b < g)
    (meas : Measurable x) (inc : StrictMonoOn x (Ici b))
    (eq : ∀ t ≥ b, (∫ g, x (min t g) ∂μ) = ∫ g, x (min t g) ∂ν) :
    μ = ν := by
  have tail (t : ℝ) (ht : b ≤ t) : μ (Ioi t) = ν (Ioi t) := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine tendsto_nhds_unique (profile_tail μ x b t old meas inc ht)
      ((profile_tail ν x b t old' meas inc ht).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    change t < s at hs
    rw [eq t ht,eq s (ht.trans hs.le)]
  have full (ρ : Measure ℝ) (ho : ∀ᵐ g ∂ρ, b < g) : ρ (Ioi b) = ρ univ := by
    exact measure_congr (eventuallyEqSet_univ.mpr ho)
  have mass := (full μ old).symm.trans ((tail b le_rfl).trans (full ν old'))
  apply Measure.ext_of_Iic
  intro t
  rcases le_total b t with ht|ht
  · rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _),tail t ht,mass]
  have h₁ : μ (Iic t) = 0 := measure_mono_null (Iic_subset_Iic.mpr ht) (by simpa only [not_lt, Iic] using (ae_iff.mp old))
  have h₂ : ν (Iic t) = 0 := measure_mono_null (Iic_subset_Iic.mpr ht) (by simpa only [not_lt, Iic] using (ae_iff.mp old'))
  exact h₁.trans h₂.symm

/-- Finite differences bracket the tail without a moment or density hypothesis. -/
theorem profile_secant (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ → ℝ)
    (b t s : ℝ) (old : ∀ᵐ g ∂μ, b < g) (meas : Measurable x)
    (inc : StrictMonoOn x (Ici b)) (ht : b ≤ t) (hs : t < s)
    (y z η : ℝ) (hy : |y - ∫ g, x (min t g) ∂μ| ≤ η)
    (hz : |z - ∫ g, x (min s g) ∂μ| ≤ η) :
    μ.real (Ioi s) - 2*η/(x s-x t) ≤ (z-y)/(x s-x t) ∧
    (z-y)/(x s-x t) ≤ μ.real (Ioi t) + 2*η/(x s-x t) := by
  have h := inc ht (ht.trans hs.le) hs
  let D := x s - x t
  let f (u : ℝ) := (Ioi u).indicator (fun _ => D)
  have integrable (u) : Integrable (f u) μ :=
    (integrable_const D).indicator measurableSet_Ioi
  have val (u) : (∫ g, f u g ∂μ) = μ.real (Ioi u) * D := by
    unfold f
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul]
  have comp : ∀ᵐ g ∂μ, f s g ≤ x (min s g) - x (min t g) ∧
      x (min s g) - x (min t g) ≤ f t g := by
    filter_upwards [old] with g hg
    rcases le_or_gt g t with h₁|h₁
    · simp [f,min_eq_right h₁,min_eq_right (h₁.trans hs.le),not_lt.mpr h₁,
        not_lt.mpr (h₁.trans hs.le)]
    rcases le_or_gt g s with h₂|h₂
    · have low := inc.monotoneOn ht hg.le h₁.le
      have up := inc.monotoneOn hg.le (ht.trans hs.le) h₂
      simp only [f,indicator_of_notMem (show g ∉ Ioi s from not_lt.mpr h₂),
        indicator_of_mem (show g ∈ Ioi t from h₁),min_eq_right h₂,min_eq_left h₁.le,D]
      constructor <;> linarith
    simp [f,D,min_eq_left h₁.le,min_eq_left h₂.le,h₁,h₂]
  have i := bounded_cap μ x b s old meas inc (ht.trans hs.le)
  have j := bounded_cap μ x b t old meas inc ht
  have lo := integral_mono_ae (integrable s) (i.sub j) (comp.mono fun _ h => h.1)
  have hi := integral_mono_ae (i.sub j) (integrable t) (comp.mono fun _ h => h.2)
  simp only [val,Pi.sub_apply,integral_sub i j,D] at lo hi
  rw [abs_le] at hy hz
  constructor
  · rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (sub_pos.mpr h)]
    linarith
  rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ (sub_pos.mpr h)]
  linarith

end GhostSurvivalProof
