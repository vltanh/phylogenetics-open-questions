module

public import RateBootstrap.Model

@[expose] public section

open scoped NNReal Topology BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace RateBootstrapChallenge

open RateBootstrap

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

theorem lag_covariance (H : RateModel A B) (g : B → ℝ) (j : ℕ) (hj : 0 < j) :
    (∑ w : Fin (j + 1) → B, pathMass H w *
      (g (w 0) - mean H g) * (g (w (Fin.last j)) - mean H g)) =
        lagFormula H g j := by
  sorry

theorem variance_system (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ) :
    ∃! v : A → ℝ, (system H).mulVec v = stateMean H g := by
  sorry

theorem sampling_limit (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ)
    (v : A → ℝ) (hv : (system H).mulVec v = stateMean H g) :
    ∃ σ₂ : ℝ≥0, (σ₂ : ℝ) = correctedVariance H g v ∧
      Tendsto (fun n : ℕ => (n : ℝ) *
        ∑ w : Fin n → B, pathMass H w * (pathMean w g - mean H g)^2) atTop (𝓝 (σ₂ : ℝ)) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        Tendsto (fun n : ℕ => ∑ w : Fin n → B, pathMass H w *
          f (Real.sqrt n * (pathMean w g - mean H g))) atTop
          (𝓝 (∫ x, f x ∂(gaussianReal 0 σ₂))) := by
  sorry

theorem conditional_variance {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n)
    (w : Fin n → B) (g : B → ℝ) :
    bootstrapExpectation w g b id = 0 ∧
      bootstrapExpectation w g b (fun x => x^2) = blockVariance w g b := by
  sorry

theorem variance_mean_square_bound (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ)
    (v : A → ℝ) (hv : (system H).mulVec v = stateMean H g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n b : ℕ, 0 < b → 2 * b ≤ n →
      (∑ w : Fin n → B, pathMass H w * (blockVariance w g b - correctedVariance H g v)^2)
        ≤ C * (1 / (b : ℝ)^2 + (b : ℝ) / n) := by
  sorry

theorem block_limit (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ)
    (v : A → ℝ) (hv : (system H).mulVec v = stateMean H g)
    (σ₂ : ℝ≥0) (hs : (σ₂ : ℝ) = correctedVariance H g v)
    (b : ℕ → ℕ) (hb : ValidBlockSequence b)
    (f : ℝ → ℝ) (hf : Continuous f) (bounded : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability H n (fun w =>
      ε < |bootstrapExpectation w g (b n) f - (∫ x, f x ∂(gaussianReal 0 σ₂))|)) atTop (𝓝 0) := by
  sorry

theorem column_variance_limit (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => probability H n (fun w =>
      ε < |blockVariance w g 1 - columnVariance H g|)) atTop (𝓝 0) := by
  sorry

theorem interval_coverage (H : RateModel A B) (hmix : H.IsMixing) (g : B → ℝ)
    (v : A → ℝ) (hv : (system H).mulVec v = stateMean H g)
    (hvar : 0 < correctedVariance H g v) (b : ℕ → ℕ) (hb : ValidBlockSequence b)
    (α : ℝ) (ha : 0 < α) (ha' : α < 1) :
    Tendsto (fun n => probability H n (fun w =>
      Real.sqrt n * |pathMean w g - mean H g| ≤ absoluteQuantile w g (b n) (1 - α)))
      atTop (𝓝 (1 - α)) := by
  sorry

end RateBootstrapChallenge
