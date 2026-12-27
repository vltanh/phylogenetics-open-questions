module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma frequency_mgf {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (X : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) :
    HasSubgaussianMGF (fun ω => ∑ i, (X i ω - ∫ a, X i a ∂μ)) ((N:ℝ≥0) * (1/2)^2) μ := by
  let Z (i : Fin N) (ω : Ω) := X i ω - ∫ a, X i a ∂μ
  have iz : iIndepFun Z μ := hi.comp (γ := fun _ => ℝ)
    (fun i x => x - ∫ a, X i a ∂μ) (fun _ => measurable_id.sub_const _)
  let c (_ : Fin N) : ℝ≥0 := (‖(1:ℝ) - 0‖₊ / 2) ^ 2
  have subG : ∀ i ∈ univ, HasSubgaussianMGF (Z i) (c i) μ :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (ae_of_all μ (hb i))
  have hg := HasSubgaussianMGF.sum_of_iIndepFun iz subG
  have eq : (∑ i, c i) = (N:ℝ≥0) * (1/2)^2 := by simp [c]
  rw [eq] at hg
  exact hg

private lemma frequency_bound {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hN : 0 < N) {d : ℝ} (hd : 0 ≤ d) {Z : Ω → ℝ}
    (hg : HasSubgaussianMGF Z ((N:ℝ≥0) * (1/2)^2) μ) :
    μ.real {ω | (N:ℝ)*d/2 ≤ Z ω} ≤ Real.exp (-(N:ℝ) * d^2 / 2) := by
  have ht : 0 ≤ (N:ℝ)*d/2 := by positivity
  refine (hg.measure_ge_le ht).trans_eq ?_
  congr 1
  push_cast
  field_simp

theorem upper_frequency {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) (p d : ℝ)
    (hp : ∀ i, ∫ ω, X i ω ∂μ ≤ p) (hd : 0 ≤ d) :
    μ.real {ω | (N:ℝ) * (p + d/2) ≤ ∑ i, X i ω} ≤
      Real.exp (-(N:ℝ) * d^2 / 2) := by
  refine (measureReal_mono ?_).trans (frequency_bound hN hd (frequency_mgf μ X hm hi hb))
  intro ω hω
  have mean : (∑ i, ∫ a, X i a ∂μ) ≤ (N:ℝ)*p := by
    calc
      _ ≤ ∑ _i : Fin N, p := sum_le_sum fun i _ => hp i
      _ = _ := by simp
  change (N:ℝ) * (p + d/2) ≤ ∑ i, X i ω at hω
  change (N:ℝ)*d/2 ≤ ∑ i, (X i ω - ∫ a, X i a ∂μ)
  rw [sum_sub_distrib]
  linarith only [mean,hω]

theorem lower_frequency {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hN : 0 < N)
    (X : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hb : ∀ i ω, X i ω ∈ Set.Icc (0:ℝ) 1) (p d : ℝ)
    (hp : ∀ i, p ≤ ∫ ω, X i ω ∂μ) (hd : 0 ≤ d) :
    μ.real {ω | ∑ i, X i ω ≤ (N:ℝ) * (p - d/2)} ≤
      Real.exp (-(N:ℝ) * d^2 / 2) := by
  refine (measureReal_mono ?_).trans (frequency_bound hN hd (frequency_mgf μ X hm hi hb).neg)
  intro ω hω
  have mean : (N:ℝ)*p ≤ ∑ i, ∫ a, X i a ∂μ := by
    calc
      _ = ∑ _i : Fin N, p := by simp
      _ ≤ _ := sum_le_sum fun i _ => hp i
  change (∑ i, X i ω) ≤ (N:ℝ) * (p - d/2) at hω
  change (N:ℝ)*d/2 ≤ -(∑ i, (X i ω - ∫ a, X i a ∂μ))
  rw [sum_sub_distrib]
  linarith only [mean,hω]

end PairedMetricRooting
