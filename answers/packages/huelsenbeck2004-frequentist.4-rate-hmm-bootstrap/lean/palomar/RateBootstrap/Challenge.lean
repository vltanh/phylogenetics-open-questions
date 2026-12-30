module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open scoped NNReal Topology BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace RateBootstrap

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

structure RateModel (A B : Type*) [Fintype A] [Fintype B] where
  transition : Matrix A A ℝ
  initial : A → ℝ
  emission : A → B → ℝ
  transition_nonneg : ∀ a c, 0 ≤ transition a c
  transition_sum : ∀ a, ∑ c, transition a c = 1
  initial_nonneg : ∀ a, 0 ≤ initial a
  initial_sum : ∑ a, initial a = 1
  stationary : ∀ c, ∑ a, initial a * transition a c = initial c
  emission_nonneg : ∀ a y, 0 ≤ emission a y
  emission_sum : ∀ a, ∑ y, emission a y = 1

/-- For a finite stochastic matrix, a strictly positive power is equivalent
to irreducibility and aperiodicity. -/
def RateModel.IsMixing (H : RateModel A B) : Prop :=
  ∃ j : ℕ, 0 < j ∧ ∀ a c, 0 < (H.transition ^ j) a c

noncomputable def mean (H : RateModel A B) (g : B → ℝ) : ℝ :=
  ∑ a, H.initial a * ∑ y, H.emission a y * g y

noncomputable def stateMean (H : RateModel A B) (g : B → ℝ) (a : A) : ℝ :=
  (∑ y, H.emission a y * g y) - mean H g

noncomputable def columnVariance (H : RateModel A B) (g : B → ℝ) : ℝ :=
  ∑ a, H.initial a * ∑ y, H.emission a y * (g y - mean H g)^2

noncomputable def lagFormula (H : RateModel A B) (g : B → ℝ) (j : ℕ) : ℝ :=
  ∑ a, H.initial a * stateMean H g a *
    ((H.transition ^ j).mulVec (stateMean H g)) a

noncomputable def system (H : RateModel A B) : Matrix A A ℝ :=
  1 - H.transition + Matrix.of (fun _ c => H.initial c)

noncomputable def correctedVariance
    (H : RateModel A B) (g : B → ℝ) (v : A → ℝ) : ℝ :=
  columnVariance H g + 2 * ∑ a, H.initial a * stateMean H g a * (v a - stateMean H g a)

noncomputable def pathMass (H : RateModel A B) {n : ℕ} (w : Fin n → B) : ℝ :=
  ∑ x : Fin n → A, ∏ i : Fin n,
    H.emission (x i) (w i) *
      (if h : i.val = 0 then H.initial (x i)
      else H.transition (x ⟨i.val - 1, by omega⟩) (x i))

noncomputable def pathMean {n : ℕ} (w : Fin n → B) (g : B → ℝ) : ℝ :=
  (∑ i, g (w i)) / n

noncomputable def blockMean {n : ℕ} (w : Fin n → B) (g : B → ℝ)
    (b start : ℕ) : ℝ :=
  ((Finset.range b).sum fun j =>
    if h : start + j < n then g (w ⟨start + j, h⟩) else 0) / b

noncomputable def blockCenter {n : ℕ} (w : Fin n → B) (g : B → ℝ) (b : ℕ) : ℝ :=
  (∑ i : Fin (n - b + 1), blockMean w g b i) / (n - b + 1 : ℕ)

noncomputable def blockVariance {n : ℕ} (w : Fin n → B) (g : B → ℝ) (b : ℕ) : ℝ :=
  (b : ℝ) * (∑ i : Fin (n - b + 1), (blockMean w g b i - blockCenter w g b)^2) /
    (n - b + 1 : ℕ)

noncomputable def bootstrapValue {n : ℕ} (w : Fin n → B) (g : B → ℝ) (b : ℕ)
    (starts : Fin (n / b) → Fin (n - b + 1)) : ℝ :=
  Real.sqrt ((n / b * b : ℕ) : ℝ) *
    ((∑ i, blockMean w g b (starts i)) / (n / b : ℕ) - blockCenter w g b)

noncomputable def bootstrapExpectation {n : ℕ} (w : Fin n → B) (g : B → ℝ)
    (b : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ starts : Fin (n / b) → Fin (n - b + 1), f (bootstrapValue w g b starts)) /
    ((n - b + 1 : ℕ) ^ (n / b) : ℕ)

noncomputable def probability (H : RateModel A B) (n : ℕ)
    (event : (Fin n → B) → Prop) : ℝ := by
  classical
  exact ∑ w : Fin n → B, if event w then pathMass H w else 0

noncomputable def absoluteQuantile {n : ℕ} (w : Fin n → B) (g : B → ℝ)
    (b : ℕ) (level : ℝ) : ℝ := by
  classical
  exact sInf {q : ℝ | level ≤ bootstrapExpectation w g b
    (fun x => if |x| ≤ q then 1 else 0)}

def ValidBlockSequence (b : ℕ → ℕ) : Prop :=
  (∀ᶠ n in atTop, 0 < b n ∧ b n ≤ n) ∧
  Tendsto b atTop atTop ∧
  Tendsto (fun n => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0)

end RateBootstrap
-- END SHARED DEFINITIONS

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
