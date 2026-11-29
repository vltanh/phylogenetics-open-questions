import CriticalTKF.Main

noncomputable section
open Set MeasureTheory

namespace CriticalTKFChallenge

open CriticalTKF

theorem generator_first_second (α n : ℝ) :
    generator α (fun x => x) n = α ∧
    generator α (fun x => x ^ 2) n = (2 * α + 2) * n + α := by
  exact CriticalTKF.generator_first_second α n

theorem moment_curve_solution {α m₀ s₀ t : ℝ} (c : MomentCurve α m₀ s₀)
    (ht : 0 ≤ t) :
    c.mean t = meanFlow α m₀ t ∧ c.second t = secondFlow α m₀ s₀ t := by
  exact CriticalTKF.moment_curve_solution c ht

theorem variance_from_second (α m v t : ℝ) :
    secondFlow α m (v + m ^ 2) t - (meanFlow α m t) ^ 2 =
      varianceFlow α m v t := by
  exact CriticalTKF.variance_from_second α m v t

theorem moment_flow_composition (α m v s t : ℝ) :
    meanFlow α (meanFlow α m s) t = meanFlow α m (s + t) ∧
    varianceFlow α (meanFlow α m s) (varianceFlow α m v s) t =
      varianceFlow α m v (s + t) := by
  exact CriticalTKF.moment_flow_composition α m v s t

theorem fork_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A X Y : Ω → ℝ) (a b : ℝ)
    (hA : Integrable A μ) (hA2 : Integrable (fun ω => A ω ^ 2) μ)
    (hX : (∫ ω, X ω ∂μ) = (∫ ω, A ω ∂μ) + a)
    (hY : (∫ ω, Y ω ∂μ) = (∫ ω, A ω ∂μ) + b)
    (hXY : (∫ ω, X ω * Y ω ∂μ) = (∫ ω, (A ω + a) * (A ω + b) ∂μ)) :
    (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ) =
      (∫ ω, A ω ^ 2 ∂μ) - (∫ ω, A ω ∂μ) ^ 2 := by
  exact CriticalTKF.fork_covariance μ A X Y a b hA hA2 hX hY hXY

theorem invariant_preserved {α : ℝ} (hα : 0 < α) (m v t : ℝ) :
    momentInvariant α (meanFlow α m t) (varianceFlow α m v t) =
      momentInvariant α m v := by
  exact CriticalTKF.invariant_preserved hα m v t

theorem ancestor_mean_inverse {α : ℝ} (hα : 0 < α) {m : ℝ} (hm : 0 ≤ m)
    (C : ℝ) : ancestorMean α C (m ^ 2 / α + m + C) = m := by
  exact CriticalTKF.ancestor_mean_inverse hα hm C

theorem positive_immigration_pair {α : ℝ} (hα : 0 < α) (p : PairHistory) :
    let C := momentInvariant α (p.meanLeft α) (p.varianceLeft α)
    C = momentInvariant α p.rootMean p.rootVariance ∧
    ancestorMean α C (p.covariance α) = meanFlow α p.rootMean p.shared ∧
    pairDistance α C (p.meanLeft α) (p.meanRight α) (p.covariance α) =
      p.left + p.right := by
  exact CriticalTKF.positive_immigration_pair hα p

theorem zero_immigration_pair (p : PairHistory) (hm : 0 < p.rootMean) :
    p.meanLeft 0 = p.rootMean ∧ p.meanRight 0 = p.rootMean ∧
    (p.varianceLeft 0 + p.varianceRight 0 - 2 * p.covariance 0) /
      (2 * p.rootMean) = p.left + p.right := by
  exact CriticalTKF.zero_immigration_pair p hm

theorem empty_zero_immigration (p : PairHistory) (hm : p.rootMean = 0)
    (hv : p.rootVariance = 0) :
    p.meanLeft 0 = 0 ∧ p.meanRight 0 = 0 ∧ p.varianceLeft 0 = 0 ∧
      p.varianceRight 0 = 0 ∧ p.covariance 0 = 0 := by
  exact CriticalTKF.empty_zero_immigration p hm hv

theorem immigration_calibration {α mi mj C : ℝ} (hα : 0 < α)
    (hmi : 0 ≤ mi) (hmj : 0 ≤ mj) (hne : mi ≠ mj) :
    calibratedImmigration mi mj (mi ^ 2 / α + mi + C) (mj ^ 2 / α + mj + C) = α := by
  exact CriticalTKF.immigration_calibration hα hmi hmj hne

theorem ancestor_separation {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ |(a ^ 2 / α + a) - (b ^ 2 / α + b)| := by
  exact CriticalTKF.ancestor_separation hα ha hb

theorem ancestor_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D : ℝ) :
    |a - b| ≤ |(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D| := by
  exact CriticalTKF.ancestor_error_bound hα ha hb C D

theorem distance_error_bound {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C D mi mj ni nj : ℝ) :
    |pairDistance α C mi mj (a ^ 2 / α + a + C) -
      pairDistance α D ni nj (b ^ 2 / α + b + D)| ≤
    (|mi - ni| + |mj - nj| +
      2 * (|(a ^ 2 / α + a + C) - (b ^ 2 / α + b + D)| + |C - D|)) / α := by
  exact CriticalTKF.distance_error_bound hα ha hb C D mi mj ni nj

theorem ancestor_order {α a b : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (C : ℝ) : a < b ↔ a ^ 2 / α + a + C < b ^ 2 / α + b + C := by
  exact CriticalTKF.ancestor_order hα ha hb C

end CriticalTKFChallenge
