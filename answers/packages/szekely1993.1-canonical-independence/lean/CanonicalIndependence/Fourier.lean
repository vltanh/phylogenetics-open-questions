import CanonicalIndependence.Independence

noncomputable section
namespace CanonicalIndependence

open MvPolynomial
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : NormalizedHadamard ι)

lemma orthogonal_cast (K : Type*) [CommRing K] (i k : Option ι) :
    ∑ j, (H.entry i j : K) * (H.entry k j : K) =
      if i = k then (Fintype.card (Option ι) : K) else 0 := by
  have h := congrArg (fun z : ℤ => (z : K)) (H.orthogonal i k)
  simpa using h

/-- Polynomial substitution by the transpose Fourier matrix divided by its order
is a left inverse to substitution by the Fourier matrix. -/
theorem inverse_fourier_on_generator (K : Type*) [Field K]
    (hN : (Fintype.card (Option ι) : K) ≠ 0) (i : Option ι) :
    aeval (inverseFourier K H) (fourier K H i) = X i := by
  classical
  simp only [fourier, map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq, aeval_X, inverseFourier]
  calc
    _ = ∑ k, C ((Fintype.card (Option ι) : K)⁻¹ *
        (∑ j, (H.entry i j : K) * (H.entry k j : K))) * X k := by
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = X i := by
      simp only [orthogonal_cast]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, inv_mul_cancel₀ hN, map_one, one_mul]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp

theorem fourier_substitution_injective (K : Type*) [Field K]
    (hN : (Fintype.card (Option ι) : K) ≠ 0) :
    Function.Injective (aeval (fourier K H) : MvPolynomial (Option ι) K → MvPolynomial (Option ι) K) := by
  have hleft : (aeval (inverseFourier K H)).comp (aeval (fourier K H)) =
      AlgHom.id K (MvPolynomial (Option ι) K) := by
    ext1 i
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    exact inverse_fourier_on_generator H K hN i
  intro p q hpq
  have h := congrArg (aeval (inverseFourier K H)) hpq
  simpa only [← AlgHom.comp_apply, hleft, AlgHom.id_apply] using h

theorem pattern_coordinates_independent (K : Type*) [Field K]
    (horder : Fintype.card (Option ι) ≠ 2)
    (hN : (Fintype.card (Option ι) : K) ≠ 0) :
    AlgebraicIndependent K (inPatternCoordinates K H) := by
  change AlgebraicIndependent K (fun i => aeval (fourier K H) (canonical K H i))
  simpa [Function.comp_def] using
    (canonical_independent (K := K) H horder).map'
      (f := aeval (fourier K H)) (fourier_substitution_injective H K hN)

/-- The equality of positive and negative row weights is proved from orthogonality. -/
theorem balanced_exponents (i : ι) :
    ∑ j, plusExponent H i j = ∑ j, minusExponent H i j := by
  classical
  have hrow : ∑ j, H.entry (some i) j = 0 := by
    simpa only [H.first_row, mul_one, Option.some_ne_none, ↓reduceIte] using
      H.orthogonal (some i) none
  have hdiff : (∑ j, plusExponent H i j : ℤ) - (∑ j, minusExponent H i j : ℤ) = 0 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, H.entry (some i) j := by
        apply Finset.sum_congr rfl
        intro j _
        rcases H.signs (some i) j with h | h <;>
          simp [plusExponent, minusExponent, h]
      _ = 0 := hrow
  exact_mod_cast (sub_eq_zero.mp hdiff)

lemma fourier_char_two (K : Type*) [CommRing K] [CharP K 2] (i : Option ι) :
    fourier K H i = ∑ j : Option ι, X j := by
  unfold fourier
  apply Finset.sum_congr rfl
  intro j _
  rcases H.signs i j with h | h <;> simp [h, CharTwo.neg_one_eq_one]

/-- In characteristic two the original pattern-coordinate binomials all collapse,
although the binomials in independent Fourier indeterminates remain independent. -/
theorem pattern_binomial_char_two (K : Type*) [CommRing K] [CharP K 2] (i : ι) :
    inPatternCoordinates K H (some i) = 0 := by
  classical
  have hc : ∀ a : Option ι →₀ ℕ,
      aeval (fourier K H) (monomial a (1 : K)) =
        (∑ j : Option ι, X j : MvPolynomial (Option ι) K) ^ (∑ j, a j) := by
    intro a
    rw [aeval_monomial, Finsupp.prod_fintype]
    · simp only [map_one, one_mul, fourier_char_two]
      exact Finset.prod_pow_eq_pow_sum _ _ _
    · intro j
      exact pow_zero _
  simp only [inPatternCoordinates, canonical, map_sub, hc, balanced_exponents, sub_self]

end CanonicalIndependence
