module
public import SokalDrop.Selection
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem fixed_group_law (a ρ x : ℝ) (hρ : 0 < ρ) :
    betaLaw a {u | ρ * coord u ≤ x} = betaLaw a (Iic ((1+x/ρ)/2)) := by
  congr 1
  ext u
  simp only [mem_ofPred_eq, mem_Iic, coord, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  rw [← sub_le_iff_le_add', le_div_iff₀ hρ]
  constructor <;> intro h <;> linarith

theorem independent_candidates (a ρ x : ℝ) (ha : 0 < a) (hρ : 0 < ρ) (m : ℕ) :
    (Measure.pi (fun _ : Fin m => betaLaw a)) {u | ∀ i, ρ * coord (u i) ≤ x} =
      (betaLaw a (Iic ((1+x/ρ)/2))) ^ m := by
  let : IsProbabilityMeasure (betaLaw a) := isProbabilityMeasureBeta ha ha
  have he : {u : Fin m → ℝ | ∀ i, ρ*coord (u i) ≤ x} =
      univ.pi (fun _ => {v : ℝ | ρ * coord v ≤ x}) := by ext; simp
  rw [he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    fixed_group_law _ _ _ hρ]

theorem selected_tail (ν : Measure ℝ) (ρ previous cut : ℝ) (hρ : 0 < ρ) (rules : List Constraint) :
    (ProbabilityTheory.cond ν (region rules)) {u | cut ≤ previous - ρ * coord u} =
      ν (region rules ∩ Iic ((1+(previous-cut)/ρ)/2)) / ν (region rules) := by
  have he : {u : ℝ | cut ≤ previous - ρ * coord u} = Iic ((1+(previous-cut)/ρ)/2) := by
    ext u
    simp only [mem_ofPred_eq, mem_Iic, coord, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    rw [← sub_le_iff_le_add', le_div_iff₀ hρ]
    constructor <;> intro h <;> linarith
  rw [he, cond_apply (measurable_region rules)]
  exact mul_comm _ _

theorem spherical_null (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (betaLaw a) ∧ NullSingletonClass (betaLaw a) := by
  refine ⟨isProbabilityMeasureBeta ha ha, ?_⟩
  unfold betaLaw betaMeasure
  infer_instance

private theorem continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp h)

private theorem has_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) : ∃ x, cdf μ x = b := by
  have lo := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hb)).exists
  have hi := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hb')).exists
  exact mem_range_of_exists_le_of_exists_ge (continuous_cdf μ)
    (lo.imp fun _ h => le_of_lt h) (hi.imp fun _ h => le_of_lt h)

theorem exact_pvalue (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    μ {x | cdf μ x ≤ α} = ENNReal.ofReal α := by
  let E := {x | cdf μ x ≤ α}
  have lower : α ≤ μ.real E := by
    obtain ⟨v,hv⟩ := has_quantile μ hα hα'
    rw [← hv, cdf_eq_real]
    apply measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _)
    intro x hx
    exact (monotone_cdf μ hx).trans_eq hv
  have upper : μ.real E ≤ α := by
    by_contra! hn
    obtain ⟨b,hab,hb⟩ := exists_between hn
    obtain ⟨v,hv⟩ := has_quantile μ (hα.trans hab) (hb.trans_le (measureReal_le_one))
    have hs : E ⊆ Iic v := by
      intro x hx
      change x ≤ v
      by_contra! h
      have le := ((monotone_cdf μ h.le).trans hx)
      rw [hv] at le
      exact (not_le_of_gt hab) le
    have bound := measureReal_mono (μ := μ) hs
    rw [← cdf_eq_real, hv] at bound
    linarith
  have he := le_antisymm upper lower
  change μ E = ENNReal.ofReal α
  rw [← he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Every interior size is attained by a threshold in the actual drop after selection. -/
theorem exact_cut (ν : Measure ℝ) [IsFiniteMeasure ν] [NullSingletonClass ν]
    (ρ previous α : ℝ) (hρ : 0 < ρ) (hα : 0 < α)
    (hα' : α < 1) (rules : List Constraint) (hpos : ν (region rules) ≠ 0) :
    ∃ cut : ℝ, (ProbabilityTheory.cond ν (region rules)) {u | cut ≤ previous - ρ * coord u} =
      ENNReal.ofReal α := by
  let μ := ProbabilityTheory.cond ν (region rules)
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure hpos
  let : NullSingletonClass μ := ⟨fun x => by
    change (ProbabilityTheory.cond _ _) {x} = _
    rw [cond_apply (measurable_region rules)]
    have he : ν (region rules ∩ {x}) = 0 :=
      measure_mono_null inter_subset_right (measure_singleton x)
    simp [he]⟩
  obtain ⟨v,hv⟩ := has_quantile μ hα hα'
  refine ⟨previous - ρ*coord v, ?_⟩
  have he : {u : ℝ | previous - ρ * coord v ≤ previous - ρ * coord u} = Iic v := by
    ext u
    change previous - ρ * coord v ≤ previous - ρ * coord u ↔ u ≤ v
    rw [sub_le_sub_iff_left, mul_le_mul_iff_right₀ hρ]
    unfold coord
    constructor <;> intro h <;> linarith
  rw [he]
  change μ (Iic v) = _
  rw [← ofReal_cdf, hv]

/-- Scanning a predeclared family of steps can use any nonnegative error budget
whose sum is at most the desired familywise level. -/
theorem scan_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (alerts : Fin m → Set Ω) (budget : Fin m → ℝ≥0∞) (h : ∀ i, μ (alerts i) ≤ budget i) :
    μ (⋃ i, alerts i) ≤ ∑ i, budget i := by
  calc
    _ ≤ ∑' i, μ (alerts i) := measure_iUnion_le _
    _ = ∑ i, μ (alerts i) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

end SokalDrop
