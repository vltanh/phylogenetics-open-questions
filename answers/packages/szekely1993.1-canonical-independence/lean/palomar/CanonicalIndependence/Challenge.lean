import Mathlib

-- BEGIN SHARED DEFINITIONS
namespace CanonicalIndependence

open scoped BigOperators
open MvPolynomial

/-- The distinguished index `none` is the trivial character. -/
structure NormalizedHadamard (ι : Type*) [Fintype ι] [DecidableEq ι] where
  entry : Option ι → Option ι → ℤ
  signs : ∀ i j, entry i j = 1 ∨ entry i j = -1
  first_row : ∀ j, entry none j = 1
  first_col : ∀ i, entry i none = 1
  orthogonal : ∀ i j, ∑ k, entry i k * entry j k =
    if i = j then (Fintype.card (Option ι) : ℤ) else 0

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def plusExponent (H : NormalizedHadamard ι) (i : ι) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if H.entry (some i) j = 1 then 1 else 0)

def minusExponent (H : NormalizedHadamard ι) (i : ι) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => if H.entry (some i) j = -1 then 1 else 0)

/-- The binomials of Székely--Steel--Erdős, including normalization. -/
def canonical (K : Type*) [CommRing K] (H : NormalizedHadamard ι) :
    Option ι → MvPolynomial (Option ι) K
  | none => X none - 1
  | some i => monomial (plusExponent H i) 1 - monomial (minusExponent H i) 1

def leadingExponent (H : NormalizedHadamard ι) : Option ι → (Option ι →₀ ℕ)
  | none => Finsupp.single none 1
  | some i => plusExponent H i

def exponentMap (H : NormalizedHadamard ι) (a : Option ι →₀ ℕ) : Option ι →₀ ℕ :=
  ∑ i, a i • leadingExponent H i

/-- The positive-incidence matrix after deleting the trivial row and column. -/
def incidence (H : NormalizedHadamard ι) (i j : ι) : ℚ :=
  if H.entry (some i) (some j) = 1 then 1 else 0

def incidenceImage (H : NormalizedHadamard ι) (c : ι → ℚ) (j : ι) : ℚ :=
  ∑ i, c i * incidence H i j

def negativeIncidence (H : NormalizedHadamard ι) (i j : ι) : ℚ :=
  1 - incidence H i j

def tailPlusExponent (H : NormalizedHadamard ι) (i : ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun j => if H.entry (some i) (some j) = 1 then 1 else 0)

def tailMinusExponent (H : NormalizedHadamard ι) (i : ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (fun j => if H.entry (some i) (some j) = -1 then 1 else 0)

/-- Set the trivial Fourier coordinate to any fixed scalar. -/
def slicedCanonical (K : Type*) [CommRing K] (H : NormalizedHadamard ι)
    (c : K) (i : ι) : MvPolynomial ι K :=
  C c * monomial (tailPlusExponent H i) 1 - monomial (tailMinusExponent H i) 1

def fourier (K : Type*) [CommRing K] (H : NormalizedHadamard ι)
    (i : Option ι) : MvPolynomial (Option ι) K :=
  ∑ j, C (H.entry i j : K) * X j

def inverseFourier (K : Type*) [Field K] (H : NormalizedHadamard ι)
    (j : Option ι) : MvPolynomial (Option ι) K :=
  C ((Fintype.card (Option ι) : K)⁻¹) * ∑ i, C (H.entry i j : K) * X i

def inPatternCoordinates (K : Type*) [CommRing K] (H : NormalizedHadamard ι)
    (i : Option ι) : MvPolynomial (Option ι) K :=
  aeval (fourier K H) (canonical K H i)

abbrev Word (d : ℕ) := Fin d → Bool

def zeroWord (d : ℕ) : Word d := fun _ => false

abbrev NonzeroWord (d : ℕ) := {w : Word d // w ≠ zeroWord d}

def wordEquiv (d : ℕ) : Option (NonzeroWord d) ≃ Word d :=
  Equiv.optionSubtypeNe (zeroWord d)

/-- The real-valued character table of the elementary abelian two-group. -/
def walsh (d : ℕ) (r s : Word d) : ℤ :=
  ∏ k, if r k && s k then -1 else 1

def walshEntry (d : ℕ) (i j : Option (NonzeroWord d)) : ℤ :=
  walsh d (wordEquiv d i) (wordEquiv d j)

def walshCanonical (K : Type*) [CommRing K] (d : ℕ) :
    Option (NonzeroWord d) → MvPolynomial (Option (NonzeroWord d)) K
  | none => X none - 1
  | some i =>
      monomial (Finsupp.equivFunOnFinite.symm
        (fun j => if walshEntry d (some i) j = 1 then 1 else 0)) 1 -
      monomial (Finsupp.equivFunOnFinite.symm
        (fun j => if walshEntry d (some i) j = -1 then 1 else 0)) 1

def walshPatternCoordinates (K : Type*) [CommRing K] (d : ℕ)
    (i : Option (NonzeroWord d)) : MvPolynomial (Option (NonzeroWord d)) K :=
  aeval (fun r => ∑ s, C (walshEntry d r s : K) * X s) (walshCanonical K d i)

/-- Explicit two-coordinate exceptional case; no Hadamard hypothesis is needed. -/
def twoFamily (K : Type*) [CommRing K] : Bool → MvPolynomial Bool K
  | false => X false - 1
  | true => X false - X true

end
end CanonicalIndependence
-- END SHARED DEFINITIONS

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
  sorry

/-- Theorem 1: full family for normalized Hadamard matrices. -/
theorem canonical_independent {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] [Nontrivial K] (H : NormalizedHadamard ι)
    (hN : Fintype.card (Option ι) ≠ 2) : AlgebraicIndependent K (canonical K H) := by
  sorry

/-- Theorem 1: order-two family. -/
theorem two_family_independent (K : Type*) [CommRing K] :
    AlgebraicIndependent K (twoFamily K) := by
  sorry

/-- Theorem 4 proof: negative-incidence Gram identity. -/
theorem negative_incidence_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (i k : ι) :
    4 * ∑ j, negativeIncidence H i j * negativeIncidence H k j =
      (if i = k then (Fintype.card (Option ι) : ℚ) else 0) +
        (Fintype.card (Option ι) : ℚ) := by
  sorry

/-- Theorem 4 proof: strict degree gap on every slice. -/
theorem tail_degree_gap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (i : ι) :
    (tailPlusExponent H i).degree + 1 = (tailMinusExponent H i).degree := by
  sorry

/-- Theorem 4: arbitrary normalization slices. -/
theorem sliced_canonical_independent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (K : Type*) [CommRing K] [Nontrivial K]
    (c : K) : AlgebraicIndependent K (slicedCanonical K H c) := by
  sorry

/-- Proposition 5: exact inverse Fourier substitution. -/
theorem inverse_fourier_on_generator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : NormalizedHadamard ι) (K : Type*) [Field K]
    (hN : (Fintype.card (Option ι) : K) ≠ 0) (i : Option ι) :
    aeval (inverseFourier K H) (fourier K H i) = X i := by
  sorry

/-- Proposition 6: actual Walsh character matrix. -/
theorem walsh_orthogonal (d : ℕ) (r t : Word d) :
    ∑ s : Word d, walsh d r s * walsh d t s =
      if r = t then (2 : ℤ) ^ d else 0 := by
  sorry

/-- Corollary 7: independent Fourier coordinates. -/
theorem walsh_canonical_independent (K : Type*) [CommRing K] [Nontrivial K]
    (d : ℕ) (hd : 2 ≤ d) : AlgebraicIndependent K (walshCanonical K d) := by
  sorry

/-- Corollary 7: original site-pattern polynomials. -/
theorem walsh_pattern_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0) :
    AlgebraicIndependent K (walshPatternCoordinates K d) := by
  sorry

/-- Corollary 7: every tree-selected subfamily. -/
theorem walsh_pattern_subfamily_independent (K : Type*) [Field K]
    (d : ℕ) (hd : 2 ≤ d) (h2 : (2 : K) ≠ 0)
    (S : Set (Option (NonzeroWord d))) :
    AlgebraicIndependent K (fun i : S => walshPatternCoordinates K d i.val) := by
  sorry

/-- Proposition 8: characteristic-two collapse. -/
theorem walsh_pattern_char_two (K : Type*) [CommRing K] [CharP K 2]
    (d : ℕ) (i : NonzeroWord d) : walshPatternCoordinates K d (some i) = 0 := by
  sorry

end CanonicalIndependenceChallenge
