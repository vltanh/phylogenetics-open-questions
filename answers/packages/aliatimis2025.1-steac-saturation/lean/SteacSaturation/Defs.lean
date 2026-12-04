import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SteacSaturation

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

end SteacSaturation
