module
public import Drift.Gaussian

public noncomputable section

namespace DriftChallenge
open Filter Topology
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

theorem projection_error (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (u : ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (u * Real.sqrt m * (offspring m g xs - mean p g) -
        2 * u * linearSum (effect p g) xs / Real.sqrt m)^2) =
      u^2 * ((diag p g)^2 + diagonalVariance p g / m +
        2 * (1 - 1 / (m : ℝ)) * dominanceVariance p g) / m := by
  exact Drift.projection_error p g hs u m hm

theorem branch_limit (p : Law A) (r : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i))) (u : ℝ) :
    Tendsto (fun n : ℕ => charSample (r n) n (fun xs => Complex.exp (Complex.I *
      ((u * Real.sqrt n * (offspring n g xs - mean (r n) g) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp ((-additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  exact Drift.branch_limit p r g hs hr u

theorem contrast_limit (p q : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Tendsto (fun n => (left n).mass i) atTop (𝓝 (p.mass i)))
    (hr : ∀ i, Tendsto (fun n => (right n).mass i) atTop (𝓝 (q.mass i)))
    (u : ℝ) :
    Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      atTop (𝓝 (Complex.exp ((-(additiveVariance p g + additiveVariance q g) * u^2 : ℝ) : ℂ))) := by
  exact Drift.contrast_limit p q left right g hs hl hr u

theorem gaussian_contrast (p : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Filter.Tendsto (fun n => (left n).mass i) Filter.atTop (nhds (p.mass i)))
    (hr : ∀ i, Filter.Tendsto (fun n => (right n).mass i) Filter.atTop (nhds (p.mass i)))
    (u : ℝ) :
    Filter.Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      Filter.atTop (nhds (Complex.exp ((-2 * additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  exact Drift.gaussian_contrast p left right g hs hl hr u

end DriftChallenge
