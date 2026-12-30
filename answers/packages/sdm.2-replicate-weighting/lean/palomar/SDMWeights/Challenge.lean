import SDMWeights.Defs

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SDMWeights

noncomputable section

theorem covariance_in_span {m r b l : ℕ} (C : M r m) (B : M m b)
    (Sigma : M m m) (U : M m l) (K : M l l)
    (_hSigma : pd Sigma) (_hK : psd K) (hC : profiles C B)
    (hU : ∀ j, ∃ a : V b, B.mulVec a = fun i => U i j) :
    C * (Sigma + U * K * U.transpose) * C.transpose = C * Sigma * C.transpose := by
  sorry

theorem population_gram {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k : ℕ}
    (μ : M r k) (E : Ω → M r k) (G : M r r)
    (_hG : pd G) (hE : squareIntegrable ν E) (centered : meanMatrix ν E = 0) :
    meanMatrix ν (fun ω => gram G (μ + E ω) (μ + E ω)) =
      gram G μ μ + meanMatrix ν (fun ω => gram G (E ω) (E ω)) := by
  sorry

theorem population_bias_criterion {r k : ℕ} (G : M r r) (μ : M r k)
    (K : M k k) (a : V k)
    (hG : pd G) (hK : psd K) (hscale : exactScale μ a) (hident : identifiable μ) :
    minOnPositiveNormalized (gram G μ μ + K) a ↔
      ∃ c : ℝ, K.mulVec a = c • one := by
  sorry

theorem two_source_population_solution (s t v1 v2 : ℝ)
    (hs : 0 < s) (ht : 0 < t) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    let x := 1 + t * (v2 - v1) / (4 * s + t * (v1 + v2))
    let Qloss := fun u : ℝ => s * (2 * u - 2)^2 + t * (v1 * u^2 + v2 * (2 - u)^2)
    0 < x ∧ x < 2 ∧ (x = 1 ↔ v1 = v2) ∧ ∀ u, u ≠ x → Qloss x < Qloss u := by
  sorry

theorem corrected_expectation {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k R : ℕ}
    (hR : 2 ≤ R) (G : M r r) (μ : M r k) (A : Fin R → Ω → M r k)
    (_hG : pd G) (hA : ∀ j, squareIntegrable ν (A j))
    (common : ∀ j, meanMatrix ν (A j) = μ)
    (independent : ∀ i j, i ≠ j → IndepFun (A i) (A j) ν) :
    meanMatrix ν (fun ω => corrected G (fun j => A j ω)) = gram G μ μ := by
  sorry

theorem streaming_identity {r k R : ℕ} (G : M r r) (A : Fin R → M r k) :
    crossNumerator G A = gram G (∑ i, A i) (∑ i, A i) - ∑ i, gram G (A i) (A i) := by
  sorry

theorem tangent_normal_minimizer {k : ℕ} (H : M k k) (x : V k)
    (symmetric : H.transpose = H) (norm : normalized x)
    (strict : ∀ h : V k, tangent h → h ≠ 0 → 0 < quad H h)
    (normal : ∃ c : ℝ, H.mulVec x = c • one) :
    minOnNormalized H x ∧ ∀ y, minOnNormalized H y → y = x := by
  sorry

end
end SDMWeights
