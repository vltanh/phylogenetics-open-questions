module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem standardCDF_measure (t : ℝ) :
    standardCdf t = (gaussianReal 0 1).real (Set.Iic t) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp [standardCdf, gaussianPDFReal_def, div_eq_mul_inv, mul_comm]

theorem cdf_strict : StrictMono standardCdf := by
  intro a b hab
  have H : (Set.Iic b \ Set.Iic a) = Set.Ioc a b := by
    ext x
    simp [and_comm]
  have he := measureReal_sdiff (μ := gaussianReal 0 1) (Set.Iic_subset_Iic.mpr hab.le)
    measurableSet_Iic
  rw [H] at he
  have hp : (0 : ℝ) < (gaussianReal 0 1).real (Set.Ioc a b) := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
    intro h
    have hc := gaussianReal_absolutelyContinuous' 0 one_ne_zero ((measureReal_eq_zero_iff).mp h)
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hc
    linarith
  rw [standardCDF_measure, standardCDF_measure, ← sub_pos, ← he]
  exact hp

theorem abs_normal {q : ℝ} (hq : 0 ≤ q) :
    (gaussianReal 0 1).real {x | |x| ≤ q} = 2 * standardCdf q - 1 := by
  let ν := gaussianReal 0 1
  have hn : ν.map (fun x => -x) = ν := by simp [ν, gaussianReal_map_neg]
  have hm : ν.real (Set.Iio (-q)) = 1 - standardCdf q := by
    rw [standardCDF_measure, ← probReal_univ (μ := ν),
      ← measureReal_compl (μ := ν) measurableSet_Iic, measureReal_def, measureReal_def]
    conv_rhs => rw [← hn, Measure.map_apply (by fun_prop) (measurableSet_Iic.compl)]
    have h : Set.Iio (-q) = (fun x : ℝ => -x) ⁻¹' (Set.Iic q)ᶜ := by
      ext x
      simp
    rw [h]
  have he : {x : ℝ | |x| ≤ q} = Set.Iic q \ Set.Iio (-q) := by
    ext x
    simp [abs_le, and_comm]
  rw [he, measureReal_sdiff (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (by linarith)))
    measurableSet_Iio, hm, standardCDF_measure]
  ring

theorem absolute_atomless {μ : Measure Ω} {Y : Ω → ℝ}
    (h : ∀ t, μ {ω | Y ω = t} = 0) (t : ℝ) : μ {ω | |Y ω| = t} = 0 := by
  refine measure_mono_null ?_ (measure_union_null (h t) (h (-t)))
  intro ω hw
  change |Y ω| = t at hw
  rcases le_total 0 (Y ω) with hp | hn
  · exact Or.inl ((abs_of_nonneg hp).symm.trans hw)
  · rw [abs_of_nonpos hn] at hw
    exact Or.inr (show Y ω = -t by linarith)

theorem normal_atomless {μ : Measure Ω} {Y : Ω → ℝ}
    (m : Measurable Y) (h : μ.map Y = gaussianReal 0 1) (t : ℝ) : μ {ω | Y ω = t} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change μ (Y ⁻¹' {t}) = 0
  rw [← Measure.map_apply m (measurableSet_singleton _), h, measure_singleton]

end ConfidenceNetworks
