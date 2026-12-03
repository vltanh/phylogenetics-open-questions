import SDMWeights.Defs

open scoped BigOperators
open MeasureTheory

namespace SDMWeightsChallenge

open SDMWeights

/-- Lemma 1, profile through the consensus and allowed-offset span. -/
theorem covariance_profile {m r b : ℕ} (C : M r m) (B : M m b) (Sigma : M m m)
    (hSigma : pd Sigma) (hC : profiles C B) (v : V m) :
    IsLeast (Set.range fun a : V b => quad (Sigma⁻¹) (v - B.mulVec a))
      (quad ((C * Sigma * C.transpose)⁻¹) (C.mulVec v)) := by
  sorry

/-- Lemma 1, a covariance component in the profiled span disappears. -/
theorem covariance_in_span {m r b l : ℕ} (C : M r m) (B : M m b)
    (Sigma : M m m) (U : M m l) (K : M l l)
    (hSigma : pd Sigma) (hK : psd K) (hC : profiles C B)
    (hU : ∀ j, ∃ a : V b, B.mulVec a = fun i => U i j) :
    C * (Sigma + U * K * U.transpose) * C.transpose = C * Sigma * C.transpose := by
  sorry

/-- Theorem 2, noise addition in the expected ordinary Gram matrix. -/
theorem population_gram {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k : ℕ}
    (μ : M r k) (E : Ω → M r k) (G : M r r)
    (hG : pd G) (hE : squareIntegrable ν E) (centered : meanMatrix ν E = 0) :
    meanMatrix ν (fun ω => gram G (μ + E ω) (μ + E ω)) =
      gram G μ μ + meanMatrix ν (fun ω => gram G (E ω) (E ω)) := by
  sorry

/-- Theorem 2, exact interior optimality for fixed weighted least squares. -/
theorem population_bias_criterion {r k : ℕ} (G : M r r) (μ : M r k)
    (K : M k k) (a : V k)
    (hG : pd G) (hK : psd K) (hscale : exactScale μ a) (hident : identifiable μ) :
    minOnPositiveNormalized (gram G μ μ + K) a ↔
      ∃ c : ℝ, K.mulVec a = c • one := by
  sorry

/-- Theorem 2, the two-source population loss has the stated biased optimum. -/
theorem two_source_population_solution (s t v1 v2 : ℝ)
    (hs : 0 < s) (ht : 0 < t) (h1 : 0 < v1) (h2 : 0 < v2) :
    let x := 1 + t * (v2 - v1) / (4 * s + t * (v1 + v2))
    let Qloss := fun u : ℝ => s * (2 * u - 2)^2 + t * (v1 * u^2 + v2 * (2 - u)^2)
    0 < x ∧ x < 2 ∧ (x = 1 ↔ v1 = v2) ∧ ∀ u, u ≠ x → Qloss x < Qloss u := by
  sorry

/-- Theorem 3, correction has the noiseless expectation for independent repeats. -/
theorem corrected_expectation {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {r k R : ℕ}
    (hR : 2 ≤ R) (G : M r r) (μ : M r k) (A : Fin R → Ω → M r k)
    (hG : pd G) (hA : ∀ j, squareIntegrable ν (A j))
    (common : ∀ j, meanMatrix ν (A j) = μ)
    (independent : ∀ i j, i ≠ j → ProbabilityTheory.IndepFun (A i) (A j) ν) :
    meanMatrix ν (fun ω => corrected G (fun j => A j ω)) = gram G μ μ := by
  sorry

/-- Theorem 3, accumulate all cross terms by subtracting the diagonal terms. -/
theorem streaming_identity {r k R : ℕ} (G : M r r) (A : Fin R → M r k) :
    crossNumerator G A = gram G (∑ i, A i) (∑ i, A i) - ∑ i, gram G (A i) (A i) := by
  sorry

/-- Theorem 4, normalized affine solve and perturbation bound. -/
theorem stable_minimizer {r k : ℕ} (hk : 2 ≤ k) (N : M k (k - 1))
    (μ : M r k) (G : M r r) (H : M k k) (a : V k) (γ δ : ℝ)
    (hN : tangentBasis N) (hG : pd G) (symmetric : H.transpose = H)
    (hscale : exactScale μ a) (nonneg : 0 ≤ δ) (small : δ < γ)
    (gap : ∀ x : V k, tangent x → γ * product x x ≤ quad (gram G μ μ) x)
    (perturbed : ∀ x : V k, l2 ((H - gram G μ μ).mulVec x) ≤ δ * l2 x) :
    let aHat := candidate N H
    minOnNormalized H aHat ∧
      (∀ x, minOnNormalized H x → x = aHat) ∧
      l2 (aHat - a) ≤ δ * l2 a / (γ - δ) ∧
      ((∀ p, δ * l2 a / (γ - δ) < a p) → minOnPositiveNormalized H aHat) := by
  sorry

end SDMWeightsChallenge
