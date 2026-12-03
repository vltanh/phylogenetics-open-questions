import HammingPartitions.Model

open HammingPartitions
open scoped BigOperators

variable {n k r : ℕ}

namespace HammingPartitionsChallenge

theorem randomized_span_rigidity (p : Fin n → Fin k → Fin r → ℝ) (δ : ℝ)
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hδ : 0 < δ)
    (hn : 2 * ((k * (r - 1) : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * δ)
    (hp : emissionTable p δ) :
    failureMass p ≤ errorBound n k r δ := by
  sorry

theorem hamming_identifies_partitions (x y : Alignment n k r) (hk : 1 ≤ k)
    (hr : 2 ≤ r) (hx : good x) (h : hamming x = hamming y) :
    sameOrbit x y := by
  sorry

theorem hamming_decoder_probability (δ : ℝ) (hk : 1 ≤ k) (hr : 2 ≤ r) (hδ : 0 < δ)
    (hn : 2 * ((k * (r - 1) : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * δ) :
    ∃ decode : Counts n → Alignment n k r,
      ∀ p : Fin n → Fin k → Fin r → ℝ,
        emissionTable p δ → decodingError p decode ≤ errorBound n k r δ := by
  sorry

theorem hamming_risk_transfer (decode : Counts n → Alignment n k r)
    (hk : 1 ≤ k) (hr : 2 ≤ r) :
    ∃ simulate : Counts n → Alignment n k r → ℝ,
      (∀ h y, 0 ≤ simulate h y) ∧ (∀ h, ∑ y, simulate h y = 1) ∧
      ∀ p loss : Alignment n k r → ℝ,
        (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → orbitInvariant p →
        (∀ x, loss x ∈ Set.Icc (0 : ℝ) 1) →
        |(∑ x, p x * (∑ y, simulate (hamming x) y * loss y)) -
          (∑ x, p x * loss x)| ≤
          orbitFailure p decode := by
  sorry

end HammingPartitionsChallenge
