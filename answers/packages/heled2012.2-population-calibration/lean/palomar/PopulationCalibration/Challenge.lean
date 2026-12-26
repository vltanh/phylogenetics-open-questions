import Mathlib

/-!
Explicit integrated two-lineage kernels.  Every new theorem concerns these
finite expressions.  The competing-exponential/JC interpretation is stated
separately in the manuscript; no probability-space construction is hidden here.
-/
noncomputable section

namespace PopulationCalibration

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def avg (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

def pairAvg (p : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * f i j

def rootKernel (s n : ℝ) : ℝ := 1 / (1 + s * n)

def escapeKernel (s r n : ℝ) : ℝ := r * n / (1 + (s + r) * n)

def response (p n : ι → ℝ) (s : ℝ) : ℝ :=
  avg p (fun i => rootKernel s (n i))

def firstResponse (p n : ι → ℝ) (s : ℝ) : ℝ :=
  avg p (fun i => n i * rootKernel s (n i))

def effective (p n : ι → ℝ) (s : ℝ) : ℝ :=
  firstResponse p n s / response p n s

def within (p n : ι → ℝ) (s r : ℝ) : ℝ :=
  avg p (fun i =>
    (1 - escapeKernel s r (n i)) * rootKernel s (n i) +
      escapeKernel s r (n i) * response p n s)

def between (p n : ι → ℝ) (s r : ℝ) : ℝ :=
  r / (r + s) * response p n s

def pairGap (s r a b : ℝ) : ℝ :=
  r * s * (a - b) ^ 2 /
    ((1 + (s + r) * a) * (1 + (s + r) * b) *
      (1 + s * a) * (1 + s * b))

def crossGap (s t a b : ℝ) : ℝ :=
  (a - b) ^ 2 /
    ((1 + s * a) * (1 + s * b) * (1 + t * a) * (1 + t * b))

def crossDelta (s t a b : ℝ) : ℝ :=
  a * rootKernel s a * rootKernel t b -
    a * rootKernel t a * rootKernel s b

def twoPointMean (s a b : ℝ) : ℝ :=
  (a + b + 2 * s * a * b) / (2 + s * (a + b))

def lowFamily (x : ℝ) : ℝ := (x ^ 2 + 3) / (3 * x ^ 2 + 1)

def highFamily (x : ℝ) : ℝ := (1 + 3 * x ^ 2) / (3 + x ^ 2)

end PopulationCalibration

namespace PopulationCalibrationChallenge

open PopulationCalibration
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem response_pos [Nonempty ι] (p n : ι → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) :
    0 < response p n s := by
  sorry

theorem response_identity (p n : ι → ℝ) (s : ℝ)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) :
    response p n s + s * firstResponse p n s = 1 := by
  sorry

theorem effective_calibrates [Nonempty ι] (p n : ι → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i)
    (ht : ∑ i, p i = 1) (hs : 0 ≤ s) :
    rootKernel s (effective p n s) = response p n s := by
  sorry

theorem effective_zero (p n : ι → ℝ) (ht : ∑ i, p i = 1) :
    effective p n 0 = avg p n := by
  sorry

theorem within_gap (p n : ι → ℝ) (s r : ℝ) (ht : ∑ i, p i = 1)
    (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    within p n s r - response p n s =
      (1 / 2 : ℝ) * pairAvg p (fun i j => pairGap s r (n i) (n j)) := by
  sorry

theorem within_ge_response (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hr : 0 ≤ r) : response p n s ≤ within p n s r := by
  sorry

theorem within_gt_response (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) (hvar : ∃ i j, n i ≠ n j) :
    response p n s < within p n s r := by
  sorry

theorem within_eq_iff_constant (p n : ι → ℝ) (s r : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) :
    within p n s r = response p n s ↔ ∀ i j, n i = n j := by
  sorry

theorem no_common_calibration (p n : ι → ℝ) (s r z : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 < s) (hr : 0 < r) (hvar : ∃ i j, n i ≠ n j) :
    ¬ (within p n s r = rootKernel s z ∧
       between p n s r = r / (r + s) * rootKernel s z) := by
  sorry

theorem within_fast (p n : ι → ℝ) (s r : ℝ)
    (hn : ∀ i, 0 < n i) (ht : ∑ i, p i = 1)
    (hs : 0 ≤ s) (hr : 0 < r) :
    within p n s r = response p n (s + r) +
      r / (s + r) * (1 - response p n (s + r)) * response p n s := by
  sorry

theorem effective_difference [Nonempty ι] (p n : ι → ℝ) (s t : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    effective p n s - effective p n t =
      (t - s) * pairAvg p (fun i j => crossGap s t (n i) (n j)) /
        (2 * response p n s * response p n t) := by
  sorry

theorem effective_strict_decrease [Nonempty ι] (p n : ι → ℝ) (s t : ℝ)
    (hp : ∀ i, 0 < p i) (hn : ∀ i, 0 < n i)
    (hs : 0 ≤ s) (hst : s < t) (hvar : ∃ i j, n i ≠ n j) :
    effective p n t < effective p n s := by
  sorry

theorem two_point_calibration (s a b : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) :
    rootKernel s (twoPointMean s a b) =
      (rootKernel s a + rootKernel s b) / 2 := by
  sorry

theorem two_point_effective (s a b : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) :
    ((a * rootKernel s a + b * rootKernel s b) / 2) /
      ((rootKernel s a + rootKernel s b) / 2) = twoPointMean s a b := by
  sorry

theorem pair_gap_identity (s r a b : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : 0 < a) (hb : 0 < b) :
    (escapeKernel s r a - escapeKernel s r b) *
      (rootKernel s b - rootKernel s a) = pairGap s r a b := by
  sorry

theorem two_point_geometric_identity (s a b g : ℝ)
    (hden : 2 + s * (a + b) ≠ 0) (hg : g ^ 2 = a * b) :
    twoPointMean s a b - g =
      (a + b - 2 * g) * (1 - s * g) / (2 + s * (a + b)) := by
  sorry

theorem two_point_geometric_iff (s a b g : ℝ) (hs : 0 ≤ s)
    (ha : 0 < a) (hb : 0 < b) (hgpos : 0 < g) (hg : g ^ 2 = a * b)
    (hab : a ≠ b) : twoPointMean s a b = g ↔ s * g = 1 := by
  sorry

theorem fixed_rate_families (x : ℝ) (hx : 1 ≤ x) :
    twoPointMean 1 (1 / x ^ 2) 1 = lowFamily x ∧
    twoPointMean 1 1 (x ^ 2) = highFamily x ∧
    (1 / 3 : ℝ) ≤ lowFamily x ∧ highFamily x ≤ 3 := by
  sorry

theorem geometric_ratios_unbounded (x : ℝ) (hx : 1 ≤ x) :
    x / 3 ≤ lowFamily x / (1 / x) ∧
    x / 3 ≤ x / highFamily x := by
  sorry

theorem no_uniform_geometric_factor (B : ℝ) :
    ∃ x : ℝ, 1 ≤ x ∧ B < lowFamily x / (1 / x) ∧ B < x / highFamily x := by
  sorry

theorem geometric_family_means (x : ℝ) (hx : 1 ≤ x) :
    0 < 1 / x ∧ (1 / x) ^ 2 = (1 / x ^ 2) * 1 ∧
    0 < x ∧ x ^ 2 = 1 * x ^ 2 := by
  sorry

end PopulationCalibrationChallenge
