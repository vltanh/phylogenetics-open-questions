module

public import AnomalyScore.RiskDefs
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section

open Phylogenetics Phylogenetics.RootedNetwork PhyloNetwork Phylogenetics.QuartetTests
open TreeOfBlobs Ectoblob Ectoblob.Remarks Ectoblob.Coarsening
open Finset Filter Topology

namespace AnomalyScore

variable {X : Type*} [Fintype X] [DecidableEq X]

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {Γ : Type*} [Fintype Γ] {dist : Γ → ℝ}

/-- `lem:tails` One-sided Hoeffding bounds hold for the finite product law. -/
theorem one_sided_iid (hd : IsDist dist) {m : ℕ} (hm : 0 < m)
    (f : Γ → ℝ) (hb : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (q : ℝ) (hq : ∑ x, dist x * f x = q) {ε : ℝ} (he : 0 ≤ ε) :
    let prob := Real.exp (-2 * (m : ℝ) * ε^2)
    (iidProb dist m fun ω => q + ε ≤ (∑ i, f (ω i)) / m) ≤ prob ∧
    (iidProb dist m fun ω => (∑ i, f (ω i)) / m ≤ q - ε) ≤ prob := by
  classical
  let : MeasurableSpace Γ := ⊤
  let : MeasurableSingletonClass Γ := ⟨fun _ => trivial⟩
  let ν : Fin m → Measure Γ := fun _ => hd.toPMF.toMeasure
  let μ := Measure.pi ν
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hf := measurable_of_finite f
  have hmean (i : Fin m) : ∫ ω : Fin m → Γ, f (ω i) ∂μ = q := by
    have hmap : ∫ y, f y ∂μ.map (Function.eval i) = ∫ ω, f (ω i) ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable
    rw [← hmap, (measurePreserving_eval ν i).map_eq, integral_fintype Integrable.of_finite, ← hq]
    refine sum_congr rfl (fun g _ => ?_)
    change hd.toPMF.toMeasure.real {g} * f g = _
    rw [measureReal_def, hd.toPMF.toMeasure_apply_singleton g (measurableSet_singleton g),
      hd.toPMF_apply, ENNReal.toReal_ofReal (hd.1 g)]
  have hs (i : Fin m) :
      HasSubgaussianMGF (fun ω => f (ω i) - q) (1 / 4 : ℝ≥0) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc
      (μ := μ) (hf.comp (measurable_pi_apply i)).aemeasurable
      (Eventually.of_forall (fun ω => hb (ω i)))
    simp only [Function.comp_apply] at h
    rw [hmean i] at h
    norm_num at h ⊢
    exact h
  have hi : iIndepFun (fun (i : Fin m) ω => f (ω i) - q) μ :=
    iIndepFun_pi (μ := ν) (X := fun _ g => f g - q)
      (fun _ => (hf.sub_const q).aemeasurable)
  let Y := fun ω : Fin m → Γ => ∑ i, (f (ω i) - q)
  have hg : HasSubgaussianMGF Y (∑ _ : Fin m, (1/4 : ℝ≥0)) μ := by
    simpa [Y] using HasSubgaussianMGF.sum_of_iIndepFun hi
      (s := univ) (c := fun _ => (1/4 : ℝ≥0)) (fun i _ => hs i)
  have hh : ((∑ _ : Fin m, (1/4 : ℝ≥0)) : ℝ) = (m : ℝ)/4 := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have hex : -((m : ℝ) * ε)^2 / (2 * ((∑ _ : Fin m, (1/4 : ℝ≥0)) : ℝ)) =
      -2 * (m : ℝ) * ε^2 := by
    rw [hh]
    field_simp
    ring
  have hY (ω : Fin m → Γ) : Y ω = ∑ i, f (ω i) - (m : ℝ) * q := by
    simp [Y,sum_sub_distrib,nsmul_eq_mul]
  dsimp only
  rw [iidProb_eq_pi hd, iidProb_eq_pi hd, ← hex]
  constructor
  · have htail := hg.measure_ge_le (mul_nonneg hm'.le he)
    simp only [NNReal.coe_sum] at htail
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) htail
    intro ω h
    change q + ε ≤ (∑ i, f (ω i)) / m at h
    change (m : ℝ) * ε ≤ Y ω
    rw [hY]
    linarith [(le_div_iff₀ hm').mp h]
  · have htail := hg.neg.measure_ge_le (mul_nonneg hm'.le he)
    simp only [NNReal.coe_sum] at htail
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) htail
    intro ω h
    change (∑ i, f (ω i)) / m ≤ q - ε at h
    change (m : ℝ) * ε ≤ -Y ω
    rw [hY]
    linarith [(div_le_iff₀ hm').mp h]

end AnomalyScore
