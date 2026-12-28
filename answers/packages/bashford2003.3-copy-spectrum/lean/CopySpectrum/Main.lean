module

public import CopySpectrum.Defs

open scoped BigOperators

@[expose] public section

namespace CopySpectrum

/-- Theorem 1. Copied cut rank and squared Schmidt spectrum via its Gram characteristic polynomial. -/
theorem cut_spectrum {k l r a b s : ℕ} (nonemptyAlphabet : 0 < k)
    (T : Slices k a b s) (left : Fin l → Fin a ⊕ Fin s) (right : Fin r → Fin b ⊕ Fin s)
    (leftCovers : Function.Surjective left) (rightCovers : Function.Surjective right) :
    let M := copiedFlattening T left right
    M.rank = (∑ q : Fin s → Fin k, (T q).rank) ∧
    (M * Matrix.conjTranspose M).charpoly =
      Polynomial.X ^ (k ^ l - k ^ (s + a)) *
        ∏ q : Fin s → Fin k, (T q * Matrix.conjTranspose (T q)).charpoly := by
  sorry

/-- Theorem 1. Entropy of the concatenated, scaled block spectra. -/
theorem sector_entropy {sectors width : ℕ} (weight : Fin sectors → ℝ)
    (inside : Fin sectors → Fin width → ℝ)
    (hweight : ProbabilityVector weight) (hinside : ∀ q, ProbabilityVector (inside q)) :
    -(∑ q, ∑ j, (weight q * inside q j) * Real.log (weight q * inside q j)) =
      probabilityEntropy weight + ∑ q, weight q * probabilityEntropy (inside q) := by
  sorry

/-- Theorem 2. For one pair, the same-source bound or the exact largest distinct-source rank. -/
theorem quartet_ranks {m n k : ℕ} (alphabet : 2 ≤ k) (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (hp : JointLaw p) (copies : TwoCopies f) (hchannel : ValidChannels channel)
    (u v : Fin m) (distinctPair : u ≠ v) :
    (f u = f v → PassesQuartetTest p f channel u v) ∧
    (f u ≠ f v →
      (∀ w z, FourDistinct u v w z →
        (quartetFlattening p f channel u v w z).rank ≤ pairSupport p (f u) (f v)) ∧
      ∃ w z, FourDistinct u v w z ∧
        (quartetFlattening p f channel u v w z).rank = pairSupport p (f u) (f v)) := by
  sorry

/-- Theorem 2. Exact success condition for recovering all copy groups. -/
theorem recover_copy_groups {m n k : ℕ} (alphabet : 2 ≤ k) (p : (Fin n → Fin k) → ℝ)
    (f : Fin m → Fin n) (channel : Fin m → Matrix (Fin k) (Fin k) ℝ)
    (hp : JointLaw p) (copies : TwoCopies f) (hchannel : ValidChannels channel) :
    (∀ u v, u ≠ v → (PassesQuartetTest p f channel u v ↔ f u = f v)) ↔
      ∀ i j, i ≠ j → k < pairSupport p i j := by
  sorry

end CopySpectrum
