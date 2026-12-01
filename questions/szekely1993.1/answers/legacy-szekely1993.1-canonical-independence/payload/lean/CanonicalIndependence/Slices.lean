import CanonicalIndependence.Fourier

noncomputable section
namespace CanonicalIndependence

open MvPolynomial
open scoped BigOperators MonomialOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : NormalizedHadamard ι)

theorem negative_incidence_row_sum (i : ι) :
    2 * ∑ j, negativeIncidence H i j = (Fintype.card (Option ι) : ℚ) := by
  have h := incidence_row_sum H i
  simp only [negativeIncidence, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h ⊢
  linarith

theorem negative_incidence_gram (i k : ι) :
    4 * ∑ j, negativeIncidence H i j * negativeIncidence H k j =
      (if i = k then (Fintype.card (Option ι) : ℚ) else 0) +
        (Fintype.card (Option ι) : ℚ) := by
  have hi := incidence_row_sum H i
  have hk := incidence_row_sum H k
  have hg := incidence_gram H i k
  have hexpand : (∑ j, negativeIncidence H i j * negativeIncidence H k j) =
      (Fintype.card ι : ℚ) - (∑ j, incidence H i j) - (∑ j, incidence H k j) +
        ∑ j, incidence H i j * incidence H k j := by
    simp only [negativeIncidence, sub_mul, mul_sub, one_mul, mul_one,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hexpand]
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hi hk hg ⊢
  linarith

theorem negative_incidence_kernel (c : ι → ℚ)
    (hc : ∀ j, ∑ i, c i * negativeIncidence H i j = 0) : ∀ i, c i = 0 := by
  classical
  let N : ℚ := Fintype.card (Option ι)
  have hN : N ≠ 0 := by
    change (Fintype.card (Option ι) : ℚ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero (α := Option ι))
  have hs : N * ∑ i, c i = 0 := by
    calc
      _ = ∑ i, c i * (2 * ∑ j, negativeIncidence H i j) := by
        simp only [negative_incidence_row_sum, N, ← Finset.sum_mul]
        ring
      _ = 2 * ∑ j, ∑ i, c i * negativeIncidence H i j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by simp only [hc, Finset.sum_const_zero, mul_zero]
  have hsum : ∑ i, c i = 0 := (mul_eq_zero.mp hs).resolve_left hN
  intro i
  have hci : N * c i = 0 := by
    calc
      N * c i = ∑ k, c k * ((if i = k then N else 0) + N) := by
        simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, mul_comm]
      _ = ∑ k, c k * (4 * ∑ j, negativeIncidence H i j * negativeIncidence H k j) := by
        simp only [negative_incidence_gram, N]
      _ = 4 * ∑ j, negativeIncidence H i j * (∑ k, c k * negativeIncidence H k j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by simp only [hc, mul_zero, Finset.sum_const_zero]
  exact (mul_eq_zero.mp hci).resolve_left hN

lemma tail_minus_cast (i j : ι) :
    (tailMinusExponent H i j : ℚ) = negativeIncidence H i j := by
  rcases H.signs (some i) (some j) with h | h <;>
    simp [tailMinusExponent, negativeIncidence, incidence, h]

theorem tail_exponent_injective :
    Function.Injective (fun a : ι →₀ ℕ => ∑ i, a i • tailMinusExponent H i) := by
  classical
  intro a b hab
  have hkernel : ∀ j, ∑ i, ((a i : ℚ) - (b i : ℚ)) * negativeIncidence H i j = 0 := by
    intro j
    have h := congrArg (fun u : ι →₀ ℕ => (u j : ℚ)) hab
    have heq : (∑ i, (a i : ℚ) * negativeIncidence H i j) =
        ∑ i, (b i : ℚ) * negativeIncidence H i j := by
      simpa [Finset.sum_apply', Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_sum,
        Nat.cast_mul, tail_minus_cast] using h
    simpa only [sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  have hz := negative_incidence_kernel H (fun i => (a i : ℚ) - (b i : ℚ)) hkernel
  ext i
  exact_mod_cast (sub_eq_zero.mp (hz i))

theorem tail_degree_gap (i : ι) :
    (tailPlusExponent H i).degree + 1 = (tailMinusExponent H i).degree := by
  have h := balanced_exponents H i
  simp only [Fintype.sum_option, plusExponent_none, minusExponent_none, zero_add] at h
  simpa [Finsupp.degree_eq_sum, plusExponent, minusExponent, tailPlusExponent,
    tailMinusExponent, add_comm] using h

lemma negative_variables_independent (K : Type*) [CommRing K] :
    AlgebraicIndependent K (fun i : ι => -(X i : MvPolynomial ι K)) := by
  let g : ι → MvPolynomial ι K := fun i => -X i
  have hleft : (aeval g).comp (aeval g) = AlgHom.id K (MvPolynomial ι K) := by
    ext i
    simp [g]
  rw [algebraicIndependent_iff_injective_aeval]
  change Function.Injective (aeval g)
  intro p q hpq
  have h := congrArg (aeval g) hpq
  simpa only [← AlgHom.comp_apply, hleft, AlgHom.id_apply] using h

/-- Independence survives fixing the normalization coordinate to every scalar,
including zero. The result also includes the order-two case. -/
theorem sliced_canonical_independent (K : Type*) [CommRing K] [Nontrivial K]
    (c : K) : AlgebraicIndependent K (slicedCanonical K H c) := by
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let m : MonomialOrder ι := MonomialOrder.degLex
  let f : ι → MvPolynomial ι K := fun i =>
    monomial (tailMinusExponent H i) 1 - C c * monomial (tailPlusExponent H i) 1
  have hlead (i : ι) : m.Monic (f i) ∧ m.degree (f i) = tailMinusExponent H i := by
    have hlt : tailPlusExponent H i ≺[m] tailMinusExponent H i := by
      change toDegLex (tailPlusExponent H i) < toDegLex (tailMinusExponent H i)
      rw [Finsupp.DegLex.lt_iff]
      left
      have hg := tail_degree_gap H i
      simpa using Nat.lt_of_add_one_le hg.le
    have hsmall : m.degree (C c * monomial (tailPlusExponent H i) (1 : K)) ≼[m]
        tailPlusExponent H i := by
      simpa [MonomialOrder.degree_C, MonomialOrder.degree_monomial] using
        (m.degree_mul_le (f := C c) (g := monomial (tailPlusExponent H i) (1 : K)))
    have hfinal : m.degree (C c * monomial (tailPlusExponent H i) (1 : K)) ≺[m]
        m.degree (monomial (tailMinusExponent H i) (1 : K)) := by
      simpa [MonomialOrder.degree_monomial] using lt_of_le_of_lt hsmall hlt
    constructor
    · change m.leadingCoeff (f i) = 1
      dsimp [f]
      rw [m.leadingCoeff_sub_of_lt hfinal, m.leadingCoeff_monomial]
    · dsimp [f]
      rw [m.degree_sub_of_lt hfinal]
      simp [MonomialOrder.degree_monomial]
  have hf : AlgebraicIndependent K f := by
    apply independent_of_injective_leading_exponents m f (fun i => (hlead i).1)
    intro a b hab
    apply tail_exponent_injective H
    have hdeg : ∀ i, m.degree (f i) = tailMinusExponent H i := fun i => (hlead i).2
    simpa only [hdeg] using hab
  have h := hf.aeval_of_algebraicIndependent (negative_variables_independent (ι := ι) K)
  change AlgebraicIndependent K (fun i => C c * monomial (tailPlusExponent H i) 1 -
    monomial (tailMinusExponent H i) 1)
  simpa [f, neg_sub] using h

end CanonicalIndependence
