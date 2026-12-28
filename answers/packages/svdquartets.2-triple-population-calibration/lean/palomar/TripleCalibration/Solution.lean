import TripleCalibration.Inverse

namespace TripleCalibrationChallenge
open TripleCalibration
open scoped BigOperators
noncomputable section

theorem gene_contrasts (u v w d : ℝ) :
    geneExpect u v w d (fun i j _ => pairContrast i j) = u * v ∧
    geneExpect u v w d (fun i _ k => pairContrast i k) = u * w * d ∧
    geneExpect u v w d thirdContrast = u * v * w * d := by
  exact TripleCalibration.gene_contrasts u v w d

theorem jc_channel_pair (a b : ℝ) (i j : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * pairContrast x y) =
      a * b * pairContrast i j := by
  exact TripleCalibration.jc_channel_pair a b i j

theorem jc_channel_third (a b c : ℝ) (i j k : DNA) :
    (∑ x, jc a i x * ∑ y, jc b j y * ∑ z, jc c k z * thirdContrast x y z) =
      a * b * c * thirdContrast i j k := by
  exact TripleCalibration.jc_channel_third a b c i j k

theorem waitMoment_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z : ℝ) :
    waitMoment c k z = Real.exp (-z) * c / (c + k) := by
  exact TripleCalibration.waitMoment_eq hc hk z

theorem truncatedWait_eq {c k : ℝ} (hc : 0 < c) (hk : 0 ≤ k) (z d : ℝ) :
    truncatedWait c k z d =
      Real.exp (-z) * c / (c + k) * (1 - Real.exp (-(c + k) * d)) := by
  exact TripleCalibration.truncatedWait_eq hc hk z d

theorem coalescent_pair_formula {c : ℝ} (hc : 0 < c) (t : ℝ) :
    coalescentPair c t = Real.exp (-2 * t) * c / (c + 2) := by
  exact TripleCalibration.coalescent_pair_formula hc t

theorem coalescent_triple_formula {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentTriple c s t =
      Real.exp (-(s + 2 * t)) * c ^ 2 / ((c + 1) * (c + 2)) := by
  exact TripleCalibration.coalescent_triple_formula hc s t

theorem coalescent_algebraic_bridge {c : ℝ} (hc : 0 < c) (s t : ℝ) :
    coalescentPair c s = pairMap (attenuation c) (Real.exp (-s)) ∧
    coalescentPair c t = pairMap (attenuation c) (Real.exp (-t)) ∧
    coalescentTriple c s t =
      thirdMap (attenuation c) (Real.exp (-s)) (Real.exp (-t)) := by
  exact TripleCalibration.coalescent_algebraic_bridge hc s t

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
  exact TripleCalibration.pattern_law_moments p₀ p₁ p₂ p₄

theorem pattern_law_reconstruction (p₀ p₁ p₂ p₄ x z y : ℝ)
    (hn : 4*p₀ + 12*p₁ + 24*p₂ + 24*p₄ = 1)
    (hx : 4*p₀ + 12*p₁ - 8*p₂ - 8*p₄ = x)
    (hz : 4*p₀ - 4*p₁ + 8*p₂ - 8*p₄ = z)
    (hy : 4*p₀ - 4*p₁ - 8*p₂ + 8*p₄ = y) :
    patternLaw p₀ p₁ p₂ p₄ = recoveredLaw x z y := by
  exact TripleCalibration.pattern_law_reconstruction p₀ p₁ p₂ p₄ x z y hn hx hz hy

theorem feasible_iff_realizable (x z y : ℝ) : Feasible x z y ↔ Realizable x z y := by
  exact TripleCalibration.feasible_iff_realizable x z y

theorem parameters_unique {a u v b r s : ℝ}
    (hp : Parameters a u v) (hq : Parameters b r s)
    (hx : pairMap a u = pairMap b r) (hz : pairMap a v = pairMap b s)
    (hy : thirdMap a u v = thirdMap b r s) : a = b ∧ u = r ∧ v = s := by
  exact TripleCalibration.parameters_unique hp hq hx hz hy

theorem inverse_recovers {a u v : ℝ} (hp : Parameters a u v) :
    inverseA (pairMap a u) (pairMap a v) (thirdMap a u v) = a ∧
    inverseU (pairMap a u) (pairMap a v) (thirdMap a u v) = u ∧
    inverseV (pairMap a u) (pairMap a v) (thirdMap a u v) = v := by
  exact TripleCalibration.inverse_recovers hp

theorem explicit_rate_inverse {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    populationRate a = 1 / Real.sqrt (1 - rateRatio a) - 1 := by
  exact TripleCalibration.explicit_rate_inverse ha ha1

theorem parameters_time_coordinates {a u v : ℝ} (hp : Parameters a u v) :
    0 ≤ -Real.log u ∧ -Real.log u ≤ -Real.log v ∧
    Real.exp (-(-Real.log u)) = u ∧ Real.exp (-(-Real.log v)) = v := by
  exact TripleCalibration.parameters_time_coordinates hp

theorem pair_fibre {x a : ℝ} (hx : 0 < x) (hxa : x ≤ a) (ha1 : a < 1) :
    0 < Real.sqrt (x / a) ∧ Real.sqrt (x / a) ≤ 1 ∧
    pairMap a (Real.sqrt (x / a)) = x := by
  exact TripleCalibration.pair_fibre hx hxa ha1

theorem independent_leaf_invariance (x₁₂ x₁₃ x₂₃ y r₁ r₂ r₃ : ℝ)
    (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (h₃ : r₃ ≠ 0)
    (hx₁₂ : x₁₂ ≠ 0) (hx₁₃ : x₁₃ ≠ 0) (hx₂₃ : x₂₃ ≠ 0) :
    symmetricRatio (r₁ * r₂ * x₁₂) (r₁ * r₃ * x₁₃) (r₂ * r₃ * x₂₃)
      (r₁ * r₂ * r₃ * y) = symmetricRatio x₁₂ x₁₃ x₂₃ y := by
  exact TripleCalibration.independent_leaf_invariance x₁₂ x₁₃ x₂₃ y r₁ r₂ r₃ h₁ h₂ h₃ hx₁₂ hx₁₃ hx₂₃

theorem all_pairs_recovery {ι : Type*} {a : ℝ} (ha : 0 < a) (τ : ι → ι → ℝ) :
    (fun i j => recoverTime a (a * Real.exp (-2 * τ i j))) = τ := by
  exact TripleCalibration.all_pairs_recovery ha τ

theorem ratio_enclosure {x z y xL xU zL zU yL yU : ℝ}
    (hxL : 0 < xL) (hzL : 0 < zL) (hyL : 0 ≤ yL)
    (hx : xL ≤ x ∧ x ≤ xU) (hz : zL ≤ z ∧ z ≤ zU)
    (hy : yL ≤ y ∧ y ≤ yU) :
    yL ^ 2 / (xU * zU ^ 2) ≤ ratio x z y ∧
    ratio x z y ≤ yU ^ 2 / (xL * zL ^ 2) := by
  exact TripleCalibration.ratio_enclosure hxL hzL hyL hx hz hy

end
end TripleCalibrationChallenge
