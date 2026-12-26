import Mathlib

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Topology

set_option autoImplicit false

namespace IndelHankel

/-- The element at (i,j) is the statistic for nonempty ancestral length i+j+1. -/
def hankel (m : ℕ) (f : ℕ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => f (i.val + j.val + 1)

def unaryWeight {S : ℕ} (a b : Fin S → ℝ)
    (D : Matrix (Fin S) (Fin S) ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, a i * (D ^ n) i j * b j

/-- Whole-window deletions, including elementary intervals extending into both flanks. -/
noncomputable def wholeRate (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) * μ (n + j)

noncomputable def mixtureRate (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x, x ^ (n-1) ∂ν

noncomputable def derivative (gamma : ℝ) (μ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1-gamma) * gamma^n * wholeRate μ n

/-- A point of the closed support of the measure. -/
def Supported (ν : Measure ℝ) (x : ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ν (Metric.ball x r) ≠ 0

def AtZero (F : ℝ → ℕ → ℝ) (g : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Tendsto (fun t : ℝ => F t n / t) (𝓝[>] (0 : ℝ)) (𝓝 (g n))

def heavyRate (n : ℕ) : ℝ :=
  2 / ((n : ℝ) * ((n : ℝ)+1) * ((n : ℝ)+2))

noncomputable def heavyMatrix (m : ℕ) (gamma : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  hankel m (fun n => (1-gamma) * gamma^n / (n : ℝ))

noncomputable def heavyConstant (m : ℕ) (gamma : ℝ) : ℝ :=
  (heavyMatrix m gamma).det /
    (2 * (m : ℝ) * (Matrix.trace (heavyMatrix m gamma)) ^ (m-1))

end IndelHankel
