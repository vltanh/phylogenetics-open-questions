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

namespace CriticalTKFChallenge

open CriticalTKF

theorem generator_first_second (α n : ℝ) :
    generator α (fun x => x) n = α ∧
    generator α (fun x => x ^ 2) n = (2 * α + 2) * n + α := by
  sorry

theorem moment_curve_solution {α m₀ s₀ t : ℝ} (c : MomentCurve α m₀ s₀)
    (ht : 0 ≤ t) :
    c.mean t = meanFlow α m₀ t ∧ c.second t = secondFlow α m₀ s₀ t := by
  sorry

theorem variance_from_second (α m v t : ℝ) :
    secondFlow α m (v + m ^ 2) t - (meanFlow α m t) ^ 2 =
      varianceFlow α m v t := by
  sorry

theorem moment_flow_composition (α m v s t : ℝ) :
    meanFlow α (meanFlow α m s) t = meanFlow α m (s + t) ∧
    varianceFlow α (meanFlow α m s) (varianceFlow α m v s) t =
      varianceFlow α m v (s + t) := by
  sorry

theorem fork_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A X Y : Ω → ℝ) (a b : ℝ)
    (hA : Integrable A μ) (hA2 : Integrable (fun ω => A ω ^ 2) μ)
    (hX : (∫ ω, X ω ∂μ) = (∫ ω, A ω ∂μ) + a)
    (hY : (∫ ω, Y ω ∂μ) = (∫ ω, A ω ∂μ) + b)
    (hXY : (∫ ω, X ω * Y ω ∂μ) = (∫ ω, (A ω + a) * (A ω + b) ∂μ)) :
    (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) =
      (∫ ω, A ω ^ 2 ∂μ) - (∫ ω, A ω ∂μ) ^ 2 := by
  sorry

theorem invariant_preserved {α : ℝ} (hα : 0 < α) (m v t : ℝ) :
    momentInvariant α (meanFlow α m t) (varianceFlow α m v t) =
      momentInvariant α m v := by
  sorry

theorem ancestor_mean_inverse {α : ℝ} (hα : 0 < α) {m : ℝ} (hm : 0 ≤ m)
    (C : ℝ) : ancestorMean α C (m ^ 2 / α + m + C) = m := by
  sorry

theorem positive_immigration_pair {α : ℝ} (hα : 0 < α) (p : PairHistory) :
    let C := momentInvariant α (p.meanLeft α) (p.varianceLeft α)
    C = momentInvariant α p.rootMean p.rootVariance ∧
    ancestorMean α C (p.covariance α) = meanFlow α p.rootMean p.shared ∧
    pairDistance α C (p.meanLeft α) (p.meanRight α) (p.covariance α) =
      p.left + p.right := by
  sorry

theorem zero_immigration_pair (p : PairHistory) (hm : 0 < p.rootMean) :
    p.meanLeft 0 = p.rootMean ∧ p.meanRight 0 = p.rootMean ∧
    (p.varianceLeft 0 + p.varianceRight 0 - 2 * p.covariance 0) /
      (2 * p.rootMean) = p.left + p.right := by
  sorry

theorem empty_zero_immigration (p : PairHistory) (hm : p.rootMean = 0)
    (hv : p.rootVariance = 0) :
    p.meanLeft 0 = 0 ∧ p.meanRight 0 = 0 ∧ p.varianceLeft 0 = 0 ∧
      p.varianceRight 0 = 0 ∧ p.covariance 0 = 0 := by
  sorry

theorem immigration_calibration {α mi mj C : ℝ} (hα : 0 < α)
    (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hne : mi ≠ mj) :
    calibratedImmigration mi mj (mi ^ 2 / α + mi + C) (mj ^ 2 / α + mj + C) = α := by
  sorry

theorem ancestor_separation {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |(a ^ 2 / α + a) - (b ^ 2 / α + b)| := by
  sorry

theorem ancestor_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D : ℝ) :
    |a - b| ≤ |(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D| := by
  sorry

theorem distance_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D mi mj ni nj : ℝ) :
    |pairDistance α C mi mj (a ^ 2 / α + a + C) -
      pairDistance α D ni nj (b ^ 2 / α + b + D)| ≤
    (|mi - ni| + |mj - nj| +
      2 * (|(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D|)) / α := by
  sorry

theorem ancestor_order {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : ℝ) : a < b ↔ a ^ 2 / α + a + C < b ^ 2 / α + b + C := by
  sorry

end CriticalTKFChallenge
