module
public import Mathlib

@[expose] public noncomputable section
namespace Drift
open scoped BigOperators

variable {A : Type} [Fintype A]

structure Law (A : Type) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

def avg (p : Law A) (f : A → ℝ) : ℝ := ∑ i, p.mass i * f i

/-- Integration over ordered samples of exactly n independent gametes. -/
def iid (p : Law A) : ℕ → (List A → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => avg p (fun i => iid p n (fun xs => f (i :: xs)))

def linearSum (f : A → ℝ) : List A → ℝ
  | [] => 0
  | i :: xs => f i + linearSum f xs

def pairSum (d : A → A → ℝ) : List A → ℝ
  | [] => 0
  | i :: xs => linearSum (d i) xs + pairSum d xs

/-- For a symmetric genotype matrix this equals the ordered-pair average,
including diagonal pairs, over the empirical gamete frequencies. -/
def offspring (m : ℕ) (g : A → A → ℝ) (xs : List A) : ℝ :=
  (linearSum (fun i => g i i) xs + 2 * pairSum g xs) / (m : ℝ)^2

def mean (p : Law A) (g : A → A → ℝ) := avg p (fun i => avg p (g i))
def effect (p : Law A) (g : A → A → ℝ) (i : A) := avg p (g i) - mean p g
def dom (p : Law A) (g : A → A → ℝ) (i j : A) :=
  g i j - mean p g - effect p g i - effect p g j
def diag (p : Law A) (g : A → A → ℝ) := avg p (fun i => dom p g i i)
def centeredDiag (p : Law A) (g : A → A → ℝ) (i : A) := dom p g i i - diag p g
def additiveVariance (p : Law A) (g : A → A → ℝ) :=
  2 * avg p (fun i => (effect p g i)^2)
def dominanceVariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => avg p (fun j => (dom p g i j)^2))
def covariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => effect p g i * centeredDiag p g i)
def diagonalVariance (p : Law A) (g : A → A → ℝ) :=
  avg p (fun i => (centeredDiag p g i)^2)

def homo (p : Law A) (g : A → A → ℝ) := avg p (fun i => g i i)

def twoPoint [DecidableEq A] (i j : A) : Law A where
  mass k := ((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2
  nonneg k := by positivity
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    norm_num

/-- The conditional mean of an allele-pair trait, propagated backward over neutral
Wright–Fisher generations. On coalescence its two arguments use the same allele. -/
def ancestral (m : ℕ) (g : A → A → ℝ) : ℕ → A → A → ℝ
  | 0 => g
  | t+1 => fun i j => (1 - 1 / (m : ℝ)) * ancestral m g t i j +
      (1 / (m : ℝ)) * ((ancestral m g t i i + ancestral m g t j j) / 2)

def charSample (p : Law A) : ℕ → (List A → ℂ) → ℂ
  | 0, f => f []
  | n+1, f => ∑ i, (p.mass i : ℂ) * charSample p n (fun xs => f (i :: xs))

end Drift

namespace DriftChallenge
open Filter Topology
open Drift
open scoped BigOperators
variable {A : Type} [Fintype A]

theorem bias_component (p : Law A) (g : A → A → ℝ) : diag p g = homo p g - mean p g := by
  sorry

theorem sample_centered (p : Law A) (g : A → A → ℝ) {m : ℕ} (hm : 0 < m)
    (xs : List A) (hx : xs.length = m) :
    offspring m g xs - mean p g - diag p g / m =
      ((m : ℝ)^2)⁻¹ * (linearSum (fun i => 2 * m * effect p g i + centeredDiag p g i) xs +
      2 * pairSum (dom p g) xs) := by
  sorry

theorem exact_mean (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p g + diag p g / m := by
  sorry

theorem exact_variance (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (offspring m g xs - iid p m (offspring m g))^2) =
      2 * additiveVariance p g / m + 4 * covariance p g / (m : ℝ)^2 +
      diagonalVariance p g / (m : ℝ)^3 +
      2 * (m - 1 : ℝ) * dominanceVariance p g / (m : ℝ)^3 := by
  sorry

theorem heritability_limit (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (V h2 : ℝ) (ha : h2 * V = additiveVariance p g) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ)/2) * iid p n
      (fun xs => (offspring n g xs - iid p n (offspring n g))^2))
      Filter.atTop (nhds (h2 * V)) := by
  sorry

theorem near_frequency (p q : Law A) (g : A → A → ℝ) (K : ℝ)
    (hg : ∀ i j, |g i j| ≤ K) :
    |diag p g - diag q g| ≤ 3*K * ∑ i, |p.mass i - q.mass i| := by
  sorry

theorem coalescence_step (p : Law A) (g : A → A → ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (offspring m g) = mean p (ancestral m g 1) := by
  sorry

theorem finite_horizon (p : Law A) (g : A → A → ℝ) (m t : ℕ) :
    mean p (ancestral m g t) = homo p g + (1 - 1/(m : ℝ))^t * (mean p g - homo p g) := by
  sorry

theorem zero_drift_iff (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i) :
    (∀ p : Law A, diag p g = 0) ↔ ∀ i j, 2 * g i j = g i i + g j j := by
  sorry

theorem projection_error (p : Law A) (g : A → A → ℝ) (hs : ∀ i j, g i j = g j i)
    (u : ℝ) (m : ℕ) (hm : 0 < m) :
    iid p m (fun xs => (u * Real.sqrt m * (offspring m g xs - mean p g) -
        2 * u * linearSum (effect p g) xs / Real.sqrt m)^2) =
      u^2 * ((diag p g)^2 + diagonalVariance p g / m +
        2 * (1 - 1 / (m : ℝ)) * dominanceVariance p g) / m := by
  sorry

theorem branch_limit (p : Law A) (r : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hr : ∀ i, Tendsto (fun n => (r n).mass i) atTop (𝓝 (p.mass i))) (u : ℝ) :
    Tendsto (fun n : ℕ => charSample (r n) n (fun xs => Complex.exp (Complex.I *
      ((u * Real.sqrt n * (offspring n g xs - mean (r n) g) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp ((-additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  sorry

theorem contrast_limit (p q : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Tendsto (fun n => (left n).mass i) atTop (𝓝 (p.mass i)))
    (hr : ∀ i, Tendsto (fun n => (right n).mass i) atTop (𝓝 (q.mass i)))
    (u : ℝ) :
    Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      atTop (𝓝 (Complex.exp ((-(additiveVariance p g + additiveVariance q g) * u^2 : ℝ) : ℂ))) := by
  sorry

theorem gaussian_contrast (p : Law A) (left right : ℕ → Law A) (g : A → A → ℝ)
    (hs : ∀ i j, g i j = g j i)
    (hl : ∀ i, Filter.Tendsto (fun n => (left n).mass i) Filter.atTop (nhds (p.mass i)))
    (hr : ∀ i, Filter.Tendsto (fun n => (right n).mass i) Filter.atTop (nhds (p.mass i)))
    (u : ℝ) :
    Filter.Tendsto (fun m => charSample (left m) m (fun xs => charSample (right m) m (fun ys =>
      Complex.exp (Complex.I * (u : ℂ) * (Real.sqrt m : ℂ) *
        ((offspring m g xs - mean (left m) g - (offspring m g ys - mean (right m) g) : ℝ) : ℂ)))))
      Filter.atTop (nhds (Complex.exp ((-2 * additiveVariance p g * u^2 : ℝ) : ℂ))) := by
  sorry

end DriftChallenge
