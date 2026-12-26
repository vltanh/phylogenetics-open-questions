import Mathlib

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PriorRegion

/-- Affine interpolation with weight `w` on the second point. -/
def mix (w a b : ℝ) : ℝ := (1 - w) * a + w * b

/-- The chord of a function over a nondegenerate interval. -/
def chord (φ : ℝ → ℝ) (l u x : ℝ) : ℝ :=
  ((u - x) * φ l + (x - l) * φ u) / (u - l)

/-- A concrete two-atom moment witness, with the first atom at the lower endpoint. -/
def TwoAtomMoments (φ : ℝ → ℝ) (l u x y : ℝ) : Prop :=
  ∃ t ∈ Icc l u, ∃ w ∈ Icc (0 : ℝ) 1,
    x = mix w l t ∧ y = mix w (φ l) (φ t)

/-- Ordered posterior coordinates: highest count, middle count, lowest count. -/
def posterior (x y : ℝ) : Fin 3 → ℝ :=
  ![y / (1 + x + y), x / (1 + x + y), 1 / (1 + x + y)]

/-- Three evidences normalized by their sum. -/
def normalize (a b c : ℝ) : Fin 3 → ℝ :=
  ![a / (a + b + c), b / (a + b + c), c / (a + b + c)]

/-- MSC quartet likelihood in the odds parameter `r = 3 exp(t) - 2`.
The common multinomial coefficient is omitted because it cancels from Bayes' rule. -/
def likelihood (count total r : ℝ) : ℝ := r ^ count / (r + 2) ^ total

def oddsCoordinate (b t : ℝ) : ℝ := (3 * Real.exp t - 2) ^ b

def branchCoordinate (b z : ℝ) : ℝ := Real.log ((z ^ (1 / b) + 2) / 3)

/-- The common density tilted by the lowest-count likelihood. -/
def tilt {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) (h : Ω → NNReal) : Measure Ω :=
  ENNReal.ofReal (1 / (∫ ω, (h ω : ℝ) ∂π)) •
    π.withDensity (fun ω => (h ω : ℝ≥0∞))

end PriorRegion
