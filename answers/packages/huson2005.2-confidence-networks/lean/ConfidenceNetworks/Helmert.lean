module

public import ConfidenceNetworks.Contrasts

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem coeff_action {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (W : Readings n p)
    (θ : Fin p → ℝ) (b : Fin n) (j : Fin p) :
    gaussianRows W θ w b j = ∑ i, coeff w b i * (W i j - θ j) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, coeff_sum hw b]
  by_cases h : b.val = 0
  · simp only [gaussianRows, h, coeff, ↓reduceIte, weightedMean, mul_sub, mul_assoc, ← mul_sum]
    simp [div_mul_eq_mul_div, ← sum_div]
  · simp only [gaussianRows, h, coeff, ↓reduceIte, weightedMean, factor, mul_assoc, sub_mul,
      ite_mul, one_mul, zero_mul, div_mul_eq_mul_div, ← mul_sum, sum_sub_distrib]
    simp [← sum_div]

theorem rows_measurable {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {W : Ω → Readings n p} (m : Measurable W) (θ : Fin p → ℝ) :
    Measurable (fun ω => gaussianRows (W ω) θ w) := by
  refine measurable_pi_iff.mpr fun b => measurable_pi_iff.mpr fun j => ?_
  simp only [coeff_action hw]
  fun_prop

theorem rotate_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem coeff_dual {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (h : Readings n p)
    (s : Covariance p) : (∑ i, covarianceForm s (fun j => ∑ b, h b j * coeff w b i) / w i) =
      ∑ b, covarianceForm s (h b) := by
  simp only [covarianceForm, sum_div]
  rw [rotate_sum, rotate_sum (fun b j k => h b j * s j k * h b k)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [sum_mul, mul_sum, sum_div]
  rw [rotate_sum]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ d, (h d j * s j k * h b k) * (∑ i, coeff w b i * coeff w d i / w i) := by
      simp only [mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by simp [coeff_orthogonal hw, mul_ite]

theorem weighted_gaussian_contrasts (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (_size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    PrecisionGaussian μ (fun ω => gaussianRows (W ω) θ w) (fun _ => 0) «Σ» (fun _ => 1) := by
  obtain ⟨m, hw, symm, psd, diag, cf⟩ := law
  refine ⟨rows_measurable hw m θ, by simp, symm, psd, diag, fun h => ?_⟩
  let g : Readings n p := fun i j => ∑ b, h b j * coeff w b i
  have e (ω : Ω) : (∑ b, ∑ j, h b j * (gaussianRows (W ω) θ w b j - 0)) =
      ∑ i, ∑ j, g i j * (W ω i j - θ j) := by
    simp only [g, sub_zero, coeff_action hw, mul_sum, sum_mul, mul_assoc]
    rw [rotate_sum, rotate_sum (fun i j b => h b j * (coeff w b i * (W ω i j - θ j)))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [e, cf g, div_one]
  dsimp [g]
  rw [coeff_dual hw]

end ConfidenceNetworks
