import CanonicalIndependence.Main

noncomputable section
namespace CanonicalIndependenceChallenge

open CanonicalIndependence MvPolynomial
open scoped BigOperators

/-- Proposition 2: explicit incidence inverse. -/
theorem incidence_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (c : ι → ℚ) (i : ι) :
    (Fintype.card (Option ι) : ℚ) * ((Fintype.card (Option ι) : ℚ) - 2) * c i =
      4 * ((Fintype.card (Option ι) : ℚ) - 2) *
        (∑ j, incidence H i j * incidenceImage H c j) -
      2 * ((Fintype.card (Option ι) : ℚ) - 4) * ∑ j, incidenceImage H c j := by
  exact CanonicalIndependence.incidence_recovery H c i

/-- Theorem 1: full family for normalized Hadamard matrices. -/
theorem canonical_independent {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [Nontrivial K] (H : NormalizedHadamard ι)
    (hN : Fintype.card (Option ι) ≠ 2) : AlgebraicIndependent K (canonical K H) := by
  exact CanonicalIndependence.canonical_independent H hN

/-- Theorem 1: order-two family. -/
theorem two_family_independent (K : Type*) [CommRing K] :
    AlgebraicIndependent K (twoFamily K) := by
  exact CanonicalIndependence.two_family_independent K

/-- Theorem 4 proof: negative-incidence Gram identity. -/
theorem negative_incidence_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (i k : ι) :
    4 * ∑ j, negativeIncidence H i j * negativeIncidence H k j =
      (if i = k then (Fintype.card (Option ι) : ℚ) else 0) +
        (Fintype.card (Option ι) : ℚ) := by
  exact CanonicalIndependence.negative_incidence_gram H i k

/-- Theorem 4 proof: strict degree gap on every slice. -/
theorem tail_degree_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (i : ι) :
    (tailPlusExponent H i).degree + 1 = (tailMinusExponent H i).degree := by
  exact CanonicalIndependence.tail_degree_gap H i

/-- Theorem 4: arbitrary normalization slices. -/
theorem sliced_canonical_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (K : Type*) [CommRing K] [Nontrivial K]
    (c : K) : AlgebraicIndependent K (slicedCanonical K H c) := by
  exact CanonicalIndependence.sliced_canonical_independent H K c

/-- Proposition 5: exact inverse Fourier substitution. -/
theorem inverse_fourier_on_generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (K : Type*) [Field K]
    (hN : (Fintype.card (Option ι) : K) ≠ 0) (i : Option ι) :
    aeval (inverseFourier K H) (fourier K H i) = X i := by
  exact CanonicalIndependence.inverse_fourier_on_generator H K hN i

/-- Proposition 6: actual Walsh character matrix. -/
theorem walsh_orthogonal (d : ℕ) (r t : Word d) :
    ∑ s : Word d, walsh d r s * walsh d t s =
      if r = t then (2 : ℤ) ^ d else 0 := by
  exact CanonicalIndependence.walsh_orthogonal d r t

/-- Corollary 7: independent Fourier coordinates. -/
theorem walsh_canonical_independent (K : Type*) [CommRing K] [Nontrivial K]
    (d : ℕ) (hd : 2 ≤ d) : AlgebraicIndependent K (walshCanonical K d) := by
  exact CanonicalIndependence.walsh_canonical_independent K d hd

/-- Corollary 7: original site-pattern polynomials. -/
theorem walsh_pattern_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0) :
    AlgebraicIndependent K (walshPatternCoordinates K d) := by
  exact CanonicalIndependence.walsh_pattern_independent K d hd h2

/-- Corollary 7: every tree-selected subfamily. -/
theorem walsh_pattern_subfamily_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0)
    (S : Set (Option (NonzeroWord d))) :
    AlgebraicIndependent K (fun i : S => walshPatternCoordinates K d i.val) := by
  exact CanonicalIndependence.walsh_pattern_subfamily_independent K d hd h2 S

/-- Proposition 8: characteristic-two collapse. -/
theorem walsh_pattern_char_two (K : Type*) [CommRing K] [CharP K 2]
    (d : ℕ) (i : NonzeroWord d) : walshPatternCoordinates K d (some i) = 0 := by
  exact CanonicalIndependence.walsh_pattern_char_two K d i

end CanonicalIndependenceChallenge
