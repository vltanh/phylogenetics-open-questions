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
