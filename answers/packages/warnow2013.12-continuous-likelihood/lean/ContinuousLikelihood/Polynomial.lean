module

public import ContinuousLikelihood.Recovery

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Polynomially bounded search entropy and inverse gap give a polynomial number of sites. -/
theorem polynomial_budget (a j r k : ℕ) (δ U : ℝ) (ha : 0 < a) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log a ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * δ ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget a j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    W / k + scale j r k ≤ δ ^ 2 / 2 ∧
      N * (Real.exp (-(k : ℝ) * δ ^ 2 / 4) + Real.exp (k * scale j r k - W)) ≤ 2 / k := by
  sorry

/-- The confidence window is computed from the sample size and the model dimensions. -/
theorem polynomial_consensus {ι : Type} [Fintype ι] {n j r k : ℕ}
    (p : Law (Pattern n r)) (d : ι → Draws j r → Pattern n r)
    (T : ι → Sides n) (L : ι → Set (Law (Pattern n r))) (t₀ : ι)
    (R : Sides n) (s u U : ℝ)
    (hp : ProbabilityLaw p) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (hR : ∀ A ∈ R, internal A ∧ shortPairs p s u A)
    (hT : ∀ t, compatible (T t))
    (hQ : ∀ t v, stochastic v → quartetLaw (T t) (output (d t) v))
    (hfit : ∀ t, ∀ q ∈ L t, ∃ v, stochastic v ∧ q = output (d t) v)
    (htrue : p ∈ L t₀) (hk : 0 < k)
    (h1 : 1 ≤ U) (haU : Real.log (Fintype.card ι) ≤ U) (hd : (j : ℝ) * r ≤ U)
    (hδ : 1 ≤ U * gap s u ^ 2) (hkU : (32 * U ^ 2) ^ 2 ≤ k) :
    let N := (budget (Fintype.card ι) j r k : ℝ)
    let W := (j : ℝ) * r + Real.log (k * N)
    independentMass p (failure L T t₀ R W k) ≤ 2 / k := by
  sorry

end ContinuousLikelihood
