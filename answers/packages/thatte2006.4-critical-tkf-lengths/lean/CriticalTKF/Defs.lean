import Mathlib

noncomputable section
open Set MeasureTheory

-- BEGIN SHARED DEFINITIONS
namespace CriticalTKF

/-- Generator in integrated rate time. At state zero the death coefficient is zero. -/
def generator (α : ℝ) (f : ℝ → ℝ) (n : ℝ) : ℝ :=
  (n + α) * (f (n + 1) - f n) + n * (f (n - 1) - f n)

def meanFlow (α m t : ℝ) : ℝ := m + α * t

def secondFlow (α m s t : ℝ) : ℝ :=
  s + ((2 * α + 2) * m + α) * t + α * (α + 1) * t ^ 2

def varianceFlow (α m v t : ℝ) : ℝ := v + (2 * m + α) * t + α * t ^ 2

/-- The Kolmogorov first/second moment equations, including right derivatives at zero.
The CTMC-to-equation justification is an explicit external boundary of the formalization. -/
structure MomentCurve (α m₀ s₀ : ℝ) where
  mean : ℝ → ℝ
  second : ℝ → ℝ
  mean_zero : mean 0 = m₀
  second_zero : second 0 = s₀
  mean_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt mean α (Ici 0) t
  second_deriv : ∀ t ∈ Ici (0 : ℝ),
    HasDerivWithinAt second ((2 * α + 2) * mean t + α) (Ici 0) t

def momentInvariant (α m v : ℝ) : ℝ := v - m ^ 2 / α - m

def ancestorMean (α C covariance : ℝ) : ℝ :=
  (Real.sqrt (α ^ 2 + 4 * α * (covariance - C)) - α) / 2

def pairDistance (α C mi mj covariance : ℝ) : ℝ :=
  (mi + mj - 2 * ancestorMean α C covariance) / α

def calibratedImmigration (mi mj vi vj : ℝ) : ℝ :=
  (mi ^ 2 - mj ^ 2) / ((vi - vj) - (mi - mj))

/-- A root-to-fork path and its two daughter paths; no molecular clock is assumed. -/
structure PairHistory where
  rootMean : ℝ
  rootVariance : ℝ
  shared : ℝ
  left : ℝ
  right : ℝ
  rootMean_nonneg : 0 ≤ rootMean
  rootVariance_nonneg : 0 ≤ rootVariance
  shared_nonneg : 0 ≤ shared
  left_nonneg : 0 ≤ left
  right_nonneg : 0 ≤ right

def PairHistory.meanLeft (p : PairHistory) (α : ℝ) : ℝ :=
  meanFlow α p.rootMean (p.shared + p.left)

def PairHistory.meanRight (p : PairHistory) (α : ℝ) : ℝ :=
  meanFlow α p.rootMean (p.shared + p.right)

def PairHistory.varianceLeft (p : PairHistory) (α : ℝ) : ℝ :=
  varianceFlow α p.rootMean p.rootVariance (p.shared + p.left)

def PairHistory.varianceRight (p : PairHistory) (α : ℝ) : ℝ :=
  varianceFlow α p.rootMean p.rootVariance (p.shared + p.right)

def PairHistory.covariance (p : PairHistory) (α : ℝ) : ℝ :=
  varianceFlow α p.rootMean p.rootVariance p.shared

end CriticalTKF
-- END SHARED DEFINITIONS
