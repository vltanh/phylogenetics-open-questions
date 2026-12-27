import Mathlib

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators
open MeasureTheory Set

namespace TripleCalibration
noncomputable section

abbrev DNA := Fin 4

/-- JC transition kernel with nontrivial eigenvalue `u`. -/
def jc (u : ℝ) (i j : DNA) : ℝ :=
  if i = j then (1 + 3 * u) / 4 else (1 - u) / 4

def chi₁ : DNA → ℝ := ![1, 1, -1, -1]
def chi₂ : DNA → ℝ := ![1, -1, 1, -1]
def chi₃ : DNA → ℝ := ![1, -1, -1, 1]

/-- Ordinary pruning expectation on the rooted gene tree `((a,b),c)`.
`u,v,w` are pendant fidelities and `d` is the internal fidelity.
The root has the uniform distribution. -/
def geneExpect (u v w d : ℝ) (F : DNA → DNA → DNA → ℝ) : ℝ :=
  ∑ r, (1 / 4 : ℝ) * ∑ h, jc d r h *
    ∑ i, jc u h i * ∑ j, jc v h j * ∑ k, jc w r k * F i j k

/-- Pair Fourier contrast. Its expectation is also `(4 P(X=Y)-1)/3`. -/
def pairContrast (i j : DNA) : ℝ := if i = j then 1 else -(1 / 3)

/-- Symmetrized three-character contrast: 1, -1/3, 1/3 on the three
equality-pattern classes. -/
def thirdContrast (i j k : DNA) : ℝ :=
  if i = j ∧ j = k then 1 else if i = j ∨ i = k ∨ j = k then -(1 / 3) else 1 / 3

/-- The four equality-pattern classes after imposing the cherry exchange
symmetry. Entries are probabilities of individual ordered DNA patterns. -/
def patternLaw (p₀ p₁ p₂ p₄ : ℝ) (i j k : DNA) : ℝ :=
  if i = j ∧ j = k then p₀ else if i = j then p₁
  else if i = k ∨ j = k then p₂ else p₄

def recoveredLaw (x z y : ℝ) : DNA → DNA → DNA → ℝ :=
  patternLaw ((1 + 3*x + 6*z + 6*y)/64) ((1 + 3*x - 2*z - 2*y)/64)
    ((1 - x + 2*z - 2*y)/64) ((1 - x - 2*z + 2*y)/64)

/-- Exponential-wait expectation. `c` is a pair-coalescence rate in units
where each nontrivial JC substitution eigenvalue is -1. -/
def waitMoment (c k z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), c * Real.exp (-c * u) * Real.exp (-(z + k * u))

def truncatedWait (c k z d : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..d, c * Real.exp (-c * u) * Real.exp (-(z + k * u))

def coalescentPair (c t : ℝ) : ℝ := waitMoment c 2 (2 * t)

/-- The two exhaustive histories for three sampled lineages. In the early
history the cherry coalesces before `t`; otherwise the three lineages wait
at rate `3*c` and the remaining pair at rate `c`. -/
def coalescentTriple (c s t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..(t - s), c * Real.exp (-c * u) *
    waitMoment c 2 (s + u + 2 * t)) +
  Real.exp (-c * (t - s)) *
    (∫ u in Ioi (0 : ℝ), 3 * c * Real.exp (-(3 * c) * u) *
      waitMoment c 2 (3 * t + 3 * u))

/-- Reparameterization of the common population parameter. -/
def attenuation (c : ℝ) : ℝ := c / (c + 2)
def populationRate (a : ℝ) : ℝ := 2 * a / (1 - a)

def pairMap (a u : ℝ) : ℝ := a * u ^ 2
def thirdMap (a u v : ℝ) : ℝ := (2 * a ^ 2 / (1 + a)) * u * v ^ 2
def ratio (x z y : ℝ) : ℝ := y ^ 2 / (x * z ^ 2)
def symmetricRatio (x₁₂ x₁₃ x₂₃ y : ℝ) : ℝ := y ^ 2 / (x₁₂ * x₁₃ * x₂₃)
def rateRatio (a : ℝ) : ℝ := 4 * a / (1 + a) ^ 2

def Parameters (a u v : ℝ) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < v ∧ v ≤ u ∧ u ≤ 1

def Realizable (x z y : ℝ) : Prop :=
  ∃ a u v, Parameters a u v ∧
    pairMap a u = x ∧ pairMap a v = z ∧ thirdMap a u v = y

/-- Complete polynomial description; `x` is the cherry-pair moment. -/
def Feasible (x z y : ℝ) : Prop :=
  0 < z ∧ z ≤ x ∧ x < 1 ∧ 0 < y ∧
    y ^ 2 < x * z ^ 2 ∧ 4 * x ^ 2 * z ^ 2 ≤ y ^ 2 * (1 + x) ^ 2

def inverseA (x z y : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - ratio x z y)) / (1 + Real.sqrt (1 - ratio x z y))

def inverseU (x z y : ℝ) : ℝ := Real.sqrt (x / inverseA x z y)
def inverseV (x z y : ℝ) : ℝ := Real.sqrt (z / inverseA x z y)

/-- Recovery of the MRCA time in substitution-eigenvalue units. -/
def recoverTime (a x : ℝ) : ℝ := -(Real.log (x / a)) / 2

end
end TripleCalibration
-- END SHARED DEFINITIONS

namespace TripleCalibrationChallenge
open TripleCalibration
open scoped BigOperators
noncomputable section

theorem gene_contrasts (u v w d : ℝ) :
    geneExpect u v w d (fun i j _ => pairContrast i j) = u * v ∧
    geneExpect u v w d (fun i _ k => pairContrast i k) = u * w * d ∧
    geneExpect u v w d thirdContrast = u * v * w * d := by
  sorry

theorem jc_channel_pair (a b : ℝ) (i j : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * pairContrast x y) =
      a * b * pairContrast i j := by
  sorry

theorem jc_channel_third (a b c : ℝ) (i j k : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * ∑ z, jc c k z * thirdContrast x y z) =
      a * b * c * thirdContrast i j k := by
  sorry

theorem waitMoment_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z : ℝ) :
    waitMoment c k z = Real.exp (-z) * c / (c + k) := by
  sorry

theorem truncatedWait_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z d : ℝ) :
    truncatedWait c k z d =
      Real.exp (-z) * c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  sorry

theorem coalescent_pair_formula {c : ℝ} (hc : 0 < c) (t : ℝ) :
    coalescentPair c t = Real.exp (-2 * t) * c / (c + 2) := by
  sorry

theorem coalescent_triple_formula {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentTriple c s t =
      Real.exp (-(s + 2 * t)) * c ^ 2 / ((c + 1) * (c + 2)) := by
  sorry

theorem coalescent_algebraic_bridge {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentPair c s = pairMap (attenuation c) (Real.exp (-s)) ∧
    coalescentPair c t = pairMap (attenuation c) (Real.exp (-t)) ∧
    coalescentTriple c s t =
      thirdMap (attenuation c) (Real.exp (-s)) (Real.exp (-t)) := by
  sorry

theorem pattern_law_moments (p₀ p₁ p₂ p₄ : ℝ) :
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA, patternLaw p₀ p₁ p₂ p₄ i j k) =
      4*p₀ + 12*p₁ + 24*p₂ + 24*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * pairContrast i j) =
      4*p₀ + 12*p₁ - 8*p₂ - 8*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * pairContrast i k) =
      4*p₀ - 4*p₁ + 8*p₂ - 8*p₄ ∧
    (∑ i : DNA, ∑ j : DNA, ∑ k : DNA,
      patternLaw p₀ p₁ p₂ p₄ i j k * thirdContrast i j k) =
      4*p₀ - 4*p₁ - 8*p₂ + 8*p₄ := by
  sorry

theorem pattern_law_reconstruction (p₀ p₁ p₂ p₄ x z y : ℝ)
    (hn : 4*p₀ + 12*p₁ + 24*p₂ + 24*p₄ = 1)
    (hx : 4*p₀ + 12*p₁ - 8*p₂ - 8*p₄ = x)
    (hz : 4*p₀ - 4*p₁ + 8*p₂ - 8*p₄ = z)
    (hy : 4*p₀ - 4*p₁ - 8*p₂ + 8*p₄ = y) :
    patternLaw p₀ p₁ p₂ p₄ = recoveredLaw x z y := by
  sorry

theorem feasible_iff_realizable (x z y : ℝ) : Feasible x z y ↔ Realizable x z y := by
  sorry

theorem parameters_unique {a u v b r s : ℝ}
    (hp : Parameters a u v) (hq : Parameters b r s)
    (hx : pairMap a u = pairMap b r) (hz : pairMap a v = pairMap b s)
    (hy : thirdMap a u v = thirdMap b r s) : a = b ∧ u = r ∧ v = s := by
  sorry

theorem inverse_recovers {a u v : ℝ} (hp : Parameters a u v) :
    inverseA (pairMap a u) (pairMap a v) (thirdMap a u v) = a ∧
    inverseU (pairMap a u) (pairMap a v) (thirdMap a u v) = u ∧
    inverseV (pairMap a u) (pairMap a v) (thirdMap a u v) = v := by
  sorry

theorem explicit_rate_inverse {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    populationRate a = 1 / Real.sqrt (1 - rateRatio a) - 1 := by
  sorry

theorem parameters_time_coordinates {a u v : ℝ} (hp : Parameters a u v) :
    0 ≤ -Real.log u ∧ -Real.log u ≤ -Real.log v ∧
    Real.exp (-(-Real.log u)) = u ∧ Real.exp (-(-Real.log v)) = v := by
  sorry

theorem pair_fibre {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha1 : a < 1) :
    0 < Real.sqrt (x / a) ∧ Real.sqrt (x / a) ≤ 1 ∧
    pairMap a (Real.sqrt (x / a)) = x := by
  sorry

theorem independent_leaf_invariance (x₁₂ x₁₃ x₂₃ y r₁ r₂ r₃ : ℝ)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0)
    (hx₁₂ : x₁₂ ≠ 0) (hx₁₃ : x₁₃ ≠ 0) (hx₂₃ : x₂₃ ≠ 0) :
    symmetricRatio (r₁ * r₂ * x₁₂) (r₁ * r₃ * x₁₃) (r₂ * r₃ * x₂₃)
      (r₁ * r₂ * r₃ * y) = symmetricRatio x₁₂ x₁₃ x₂₃ y := by
  sorry

theorem all_pairs_recovery {ι : Type*} {a : ℝ} (ha : 0 < a) (τ : ι → ι → ℝ) :
    (fun i j => recoverTime a (a * Real.exp (-2 * τ i j))) = τ := by
  sorry

theorem ratio_enclosure {x z y xL xU zL zU yL yU : ℝ}
    (hxL : 0 < xL) (hzL : 0 < zL) (hyL : 0 ≤ yL)
    (hx : xL ≤ x ∧ x ≤ xU) (hz : zL ≤ z ∧ z ≤ zU)
    (hy : yL ≤ y ∧ y ≤ yU) :
    yL ^ 2 / (xU * zU ^ 2) ≤ ratio x z y ∧
    ratio x z y ≤ yU ^ 2 / (xL * zL ^ 2) := by
  sorry

end
end TripleCalibrationChallenge
