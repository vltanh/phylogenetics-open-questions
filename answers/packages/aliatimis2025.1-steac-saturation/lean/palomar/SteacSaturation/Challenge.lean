import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SteacSaturationChallenge

def saturated (K n : ℕ) : Prop :=
  3 * K ≤ 4 * n

def keep (K : ℕ) (n : Fin 3 → ℕ) : Prop :=
  ∀ i, ¬ saturated K (n i)

noncomputable def capped (r : ℝ) (K n : ℕ) : ℝ :=
  -Real.log (max (1 / (3 * (K : ℝ))) (1 - 4 * (n : ℝ) / (3 * (K : ℝ)))) / (2 * r)

noncomputable def jcMismatch (r t : ℝ) : ℝ :=
  (3 / 4) * (1 - Real.exp (-2 * r * t))

noncomputable def beta (c r : ℝ) : ℝ :=
  c / (4 * r)

noncomputable def binomialTail (K : ℕ) (p : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ((3 * K + 3) / 4) K,
    (Nat.choose K n : ℝ) * p ^ n * (1 - p) ^ (K - n)

noncomputable def pairOfExponentialAge (K : ℕ) (c r t : ℝ) : ℝ :=
  ∫ s : ℝ in Set.Ioi 0,
    c * Real.exp (-c * s) * binomialTail K (jcMismatch r (t + s))

noncomputable def normalDensity (z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (3 / 16))) * Real.exp (-z^2 / (2 * (3 / 16)))

noncomputable def pairConstant (c r t : ℝ) : ℝ :=
  (∫ z : ℝ in Set.Ioi 0, z ^ (c / (2*r)) * normalDensity z) /
    ((3 / 4) * Real.exp (-2 * r * t)) ^ (c / (2*r))

structure Categories where
  same : ℕ
  ab : ℕ
  ac : ℕ
  bc : ℕ
  different : ℕ

def Categories.toCounts (n : Categories) : Fin 3 → ℕ :=
  ![n.ac + n.bc + n.different, n.ab + n.bc + n.different, n.ab + n.ac + n.different]

def Categories.swap (n : Categories) : Categories :=
  { n with ab := n.ac, ac := n.ab }

noncomputable def gap (r : ℝ) (K : ℕ) (n : Categories) : ℝ :=
  capped r K (n.toCounts 1) - capped r K (n.toCounts 0)

noncomputable def orderedWeight (u v : ℝ) (n : Categories) : ℝ :=
  u ^ n.ab * v ^ n.ac


/-- On every admissible count the grid-floor estimator agrees with the literal JC rule. -/
theorem cap_agrees (r : ℝ) (K n : ℕ) (hK : 0 < K) (finite : ¬ saturated K n) :
    capped r K n = -Real.log (1 - 4 * (n : ℝ) / (3 * (K : ℝ))) / (2 * r) := by
  sorry

/-- The clipping correction at one site is a positive rescaling of the mismatch count. -/
theorem one_site_cap (r : ℝ) (_hr : 0 < r) (n : ℕ) (h : n ≤ 1) :
    capped r 1 n = (n : ℝ) * (Real.log 3 / (2*r)) := by
  sorry

/-- The scalar marginal saturation constant for an exponential root waiting time. -/
theorem pair_tail_limit (c r t : ℝ) (hc : 0 < c) (hr : 0 < r) (ht : 0 ≤ t) :
    Filter.Tendsto
      (fun K : ℕ => (K : ℝ) ^ beta c r * pairOfExponentialAge K c r t)
      Filter.atTop (nhds (pairConstant c r t)) := by
  sorry

/-- The number of loci eligible for averaging is controlled by the usual rare-event limit. -/
theorem all_finite_limit (p : ℕ → ℝ) (m : ℕ → ℕ) (rateLimit : ℝ)
    (hprob : ∀ k, 0 ≤ p k ∧ p k < 1)
    (small : Filter.Tendsto p Filter.atTop (nhds 0))
    (productLimit : Filter.Tendsto (fun k => (m k : ℝ) * p k) Filter.atTop (nhds rateLimit)) :
    Filter.Tendsto (fun k => (1 - p k) ^ (m k))
      Filter.atTop (nhds (Real.exp (-rateLimit))) := by
  sorry

/-- Whole-locus retention is invariant under the exchange of labels B and C. -/
theorem retention_swap (K : ℕ) (n : Categories) :
    keep K n.toCounts ↔ keep K n.swap.toCounts := by
  sorry

/-- On each kept pair of swapped alignments, the likelihood-weighted gap is nonnegative. -/
theorem ordered_trio_gap (n : Categories) (K : ℕ) (u v r : ℝ)
    (hK : 0 < K) (keepBoth : keep K n.toCounts)
    (hr : 0 < r) (hv : 0 < v) (ordered : v < u) :
    0 ≤ gap r K n * (orderedWeight u v n - orderedWeight u v n.swap) := by
  sorry

/-- An AB-only equality site among constant sites gives a strict surviving contribution. -/
theorem strict_trio_witness (K : ℕ) (u v r : ℝ) (hK : 2 ≤ K)
    (hr : 0 < r) (hv : 0 < v) (ordered : v < u) :
    let n : Categories := ⟨K-1, 1, 0, 0, 0⟩
    keep K n.toCounts ∧
      0 < gap r K n * (orderedWeight u v n - orderedWeight u v n.swap) := by
  sorry

end SteacSaturationChallenge
