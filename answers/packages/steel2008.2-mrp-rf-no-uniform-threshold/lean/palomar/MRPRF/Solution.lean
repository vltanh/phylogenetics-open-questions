import MRPRF.Transfer

/-! Wrappers with the identical statement headers as the independent challenge. -/

namespace MRPRFChallenge

noncomputable section
open MRPRF
open scoped BigOperators

/-- Local NNI table: each character changes by at most one. -/
theorem local_difference_bounds (s t : State) (a b : Bool) :
    -1 ≤ localDifference s t a b ∧ localDifference s t a b ≤ 1 := by
  exact MRPRF.local_difference_bounds s t a b

/-- The finite table equals scores on the explicitly labeled trees. -/
theorem actual_fitch_difference (h : ℕ) (χ : ℕ → Bool) :
    ((fitch χ (trueTree h)).2 : ℤ) - ((fitch χ (alternativeTree h)).2 : ℤ) =
      localDifference (fitch χ (caterpillar 0 h)).1
        (fitch χ (caterpillar (h + 1) h)).1 (χ (2 * h + 2)) (χ (2 * h + 3)) := by
  exact MRPRF.actual_fitch_difference h χ

/-- Complete local character polynomial factorization. -/
theorem nni_character_factor (a d : Mass) :
    nniCharacter a d = imbalance a * imbalance d := by
  exact MRPRF.nni_character_factor a d

/-- Actual even-caterpillar Fitch character polynomial. -/
theorem even_nni_character (r : ℕ) :
    nniCharacter (caterMass (2 * r)) (caterMass (2 * r)) =
      x ^ 2 * y ^ 2 * (evenCore r) ^ 2 := by
  exact MRPRF.even_nni_character r

/-- Lemma 2: explicit positive double sum. -/
theorem uniform_gap_closed (r : ℕ) :
    uniformGap r = centralRatio (4 * r + 4) / 2 *
      (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
        positiveMoment (i + j)) := by
  exact MRPRF.uniform_gap_closed r

/-- Lemma 2: uniform expected-score lower bound. -/
theorem uniform_gap_lower (r : ℕ) :
    centralRatio (4 * r + 4) / 64 ≤ uniformGap r := by
  exact MRPRF.uniform_gap_lower r

/-- Lemma 2: elementary square lower bound. -/
theorem central_ratio_square (m : ℕ) :
    3 * (m : ℝ) + 1 ≤ centralRatio m ^ 2 := by
  exact MRPRF.central_ratio_square m

/-- Lemma 3: all composition coefficients bounded. -/
theorem compCoeff_le (r m : ℕ) : compCoeff r m ≤ 3 ^ r * oddFact (m + 1) := by
  exact MRPRF.compCoeff_le r m

/-- Lemma 3: complete RF moment bound. -/
theorem rfMoment_sub_one_le (M : ℕ) (hM : 1 ≤ M) (q : ℝ) (hq : 1 ≤ q) :
    rfMoment M q - 1 ≤
      3 * (q - 1) * Real.exp (3 * (q - 1)) / (2 * (M : ℝ) - 1) := by
  exact MRPRF.rfMoment_sub_one_le M hM q hq

/-- Theorem 4: finite-size certificate. -/
theorem finite_size_positive (r : ℕ) (q : ℝ) (hq : 1 ≤ q)
    (hsize : (96 * (q - 1) * Real.exp (3 * (q - 1))) ^ 2 < 12 * (r : ℝ) + 13) :
    0 < certificateMargin r q := by
  exact MRPRF.finite_size_positive r q hq hsize

/-- Theorem 4: arbitrarily large positive certificates. -/
theorem arbitrarily_large_positive (q : ℝ) (hq : 1 ≤ q) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ 0 < certificateMargin r q := by
  exact MRPRF.arbitrarily_large_positive q hq N

/-- Theorem 1: finite-presentation core for every beta. -/
theorem every_fixed_beta (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) :
    ∃ r : ℕ, N ≤ r ∧ 0 < certificateMargin r (Real.exp (2 * β)) := by
  exact MRPRF.every_fixed_beta β hβ N

/-- Theorem 1: exact counting-to-actual-score finite transfer. -/
theorem finite_size_tilted_tree_loss
    (r N : ℕ) (hN : 0 < N) (q : ℝ) (hq : 1 ≤ q)
    (characters : Fin N → Fin (4 * r + 3) → ℕ → Bool)
    (common : Fin N → ℕ)
    (hsplit : (∑ u, sourceGap r (characters u)) / (N : ℝ) = uniformGap r)
    (hrefine : (∑ u, q ^ common u) / (N : ℝ) = rfMoment (4 * r + 4) q)
    (hsize : (96 * (q - 1) * Real.exp (3 * (q - 1))) ^ 2 < 12 * (r : ℝ) + 13) :
    0 < (∑ u, q ^ common u * sourceGap r (characters u)) /
      (∑ u, q ^ common u) := by
  exact MRPRF.finite_size_tilted_tree_loss r N hN q hq characters common hsplit hrefine hsize

end

end MRPRFChallenge
