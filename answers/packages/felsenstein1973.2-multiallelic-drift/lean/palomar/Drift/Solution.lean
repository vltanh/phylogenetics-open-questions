module
public import Drift.Main

public noncomputable section

namespace DriftChallenge
open Drift
open scoped BigOperators
variable {A : Type} [Fintype A]

theorem bias_component (p : Law A) (g : A → A → ℝ) : diag p g = homo p g - mean p g := by
  exact Drift.bias_component p g

theorem sample_centered (p : Law A) (g : A → A → ℝ) {m : ℕ} (hm : 0 < m)
    (xs : List A) (hx : xs.length = m) :
    offspring m g xs - mean p g - diag p g / m =
      ((m : ℝ)^2)⁻¹ * (linearSum (fun i => 2 * m * effect p g i + centeredDiag p g i) xs +
      2 * pairSum (dom p g) xs) := by
  exact Drift.sample_centered p g hm xs hx

theorem exact_mean (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p g + diag p g / m := by
  exact Drift.exact_mean p g m hm

theorem exact_variance (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (offspring m g xs - iid p m (offspring m g))^2) =
      2 * additiveVariance p g / m + 4 * covariance p g / (m : ℝ)^2 +
      diagonalVariance p g / (m : ℝ)^3 +
      2 * (m - 1 : ℝ) * dominanceVariance p g / (m : ℝ)^3 := by
  exact Drift.exact_variance p g hs m hm

theorem heritability_limit (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (V h2 : ℝ) (ha : h2 * V = additiveVariance p g) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ)/2) * iid p n
      (fun xs => (offspring n g xs - iid p n (offspring n g))^2))
      Filter.atTop (nhds (h2 * V)) := by
  exact Drift.heritability_limit p g hs V h2 ha

theorem near_frequency (p q : Law A) (g : A → A → ℝ) (K : ℝ)
    (hg : ∀ i j, |g i j| ≤ K) :
    |diag p g - diag q g| ≤ 3*K * ∑ i, |p.mass i - q.mass i| := by
  exact Drift.near_frequency p q g K hg

theorem coalescence_step (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p (ancestral m g 1) := by
  exact Drift.coalescence_step p g m hm

theorem finite_horizon (p : Law A) (g : A → A → ℝ) (m t : ℕ) :
    mean p (ancestral m g t) = homo p g + (1 - 1/(m : ℝ))^t * (mean p g - homo p g) := by
  exact Drift.finite_horizon p g m t

theorem zero_drift_iff (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i) :
    (∀ p : Law A, diag p g = 0) ↔ ∀ i j, 2 * g i j = g i i + g j j := by
  exact Drift.zero_drift_iff g hs

end DriftChallenge
