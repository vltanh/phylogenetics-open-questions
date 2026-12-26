import PairwiseAlignment.Model

open PairwiseAlignment
open scoped BigOperators

variable {n k r : ℕ}

namespace PairwiseAlignmentChallenge

theorem random_span_rigidity (p : Fin n → Fin k → ℝ) (δ : ℝ)
    (hδ : 0 < δ ∧ δ ≤ 1 / 2) (hk : 1 ≤ k)
    (hn : 2 * (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * δ) (hp : ∀ i t, p i t ∈ Set.Icc δ (1 - δ)) :
    failureMass p ≤ errorBound n k δ := by
  sorry

theorem pair_tables_identify (x y : Alignment n k r) (a : Fin r)
    (h : fullPrefixRank (indicator x a) n ∧ cubeRigid (indicator x a))
    (heq : pairCounts y = pairCounts x) : sitePermutation x y := by
  sorry

theorem hamming_identifies_sign_orbit (z y : Signs n k)
    (h : fullPrefixRank z n ∧ cubeRigid z)
    (heq : hammingCounts y = hammingCounts z) : signedPermutation z y := by
  sorry

theorem decoder_probability (a : Fin r) (δ : ℝ) (hδ : 0 < δ ∧ δ ≤ 1 / 2)
    (hk : 1 ≤ k) (hn : 2 * (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * δ) :
    ∃ decode : PairCounts n r → Alignment n k r,
      ∀ p : Fin n → Fin k → Fin r → ℝ,
        validTable p a δ → decodingError p decode ≤ errorBound n k δ := by
  sorry

theorem counting_lower_bound {Θ Ω : Type*} [Fintype Θ] [Fintype Ω]
    (p : Θ → Ω → ℝ) (decision : Ω → Θ → ℝ)
    (hp : ∀ θ x, p θ x ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x θ, 0 ≤ decision x θ) (hs : ∀ x, ∑ θ, decision x θ = 1) :
    (∑ θ, ∑ x, p θ x * decision x θ) ≤ Fintype.card Ω := by
  sorry

end PairwiseAlignmentChallenge
