module

public import AlphabetWord.Defs
import all AlphabetWord.Defs

public section

open AlphabetWord
open scoped BigOperators

namespace AlphabetWordChallenge

/-- The finite first-symbol coefficient polynomial determines the position
row entries for each output symbol. -/
theorem position_polynomial_injective (m : ℕ) (beta c q : ℝ) (posBeta : 0 < beta)
    (posExtinction : 0 < q) :
    Function.Injective (positionPolynomial m beta c q) := by
  classical
  intro left right eq
  let power (v : Fin m → ℝ) : Polynomial ℝ :=
    ∑ i, Polynomial.C (v i * q ^ i.val) * Polynomial.X ^ (m - 1 - i.val)
  let good : Set ℝ := {a | beta - c + a * c ≠ 0}
  have infinite : good.Infinite := by
    by_cases hc : c = 0
    · simpa [good, hc, posBeta.ne'] using (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)
    · have bad (a : ℝ) (ha : a ∈ goodᶜ) : a ∈ ({(c - beta) / c} : Set ℝ) := by
        have zero : beta - c + a * c = 0 := by simpa [good] using ha
        exact Set.mem_singleton_iff.mpr ((eq_div_iff hc).mpr (by linarith))
      have finite : (goodᶜ).Finite := (Set.finite_singleton _).subset (fun a ha => bad a ha)
      simpa using finite.infinite_compl
  have eqPower : power left = power right := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite.mono fun a ha => ?_
    change beta - c + a * c ≠ 0 at ha
    let d := beta - c + a * c
    have hd : d ≠ 0 := ha
    let z := (a * (1 + c) - (1 + c - beta)) / d
    have dz : d * z = a * (1 + c) - (1 + c - beta) := by
      unfold z
      field_simp
    have divD : (denominator c).eval z = beta / d := by
      apply (eq_div_iff hd).mpr
      simp only [denominator, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      dsimp [d] at dz ⊢
      linear_combination (-c) * dz
    have evalN : (numerator beta c).eval z = a * (denominator c).eval z := by
      simp only [numerator, denominator, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
      dsimp [d] at dz
      linear_combination dz
    have cancel : (denominator c).eval z ^ (m - 1) ≠ 0 := by
      rw [divD]
      exact pow_ne_zero _ (div_ne_zero posBeta.ne' hd)
    have factor (v : Fin m → ℝ) :
        (positionPolynomial m beta c q v).eval z =
          (denominator c).eval z ^ (m - 1) * (power v).eval a := by
      simp only [positionPolynomial, power, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, evalN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have sum_exp : m - 1 - i.val + i.val = m - 1 := by have := i.isLt; omega
      have dPowers : (denominator c).eval z ^ (m - 1 - i.val) *
          (denominator c).eval z ^ i.val = (denominator c).eval z ^ (m - 1) := by
        rw [← pow_add, sum_exp]
      rw [mul_pow]
      calc
        _ = ((denominator c).eval z ^ (m - 1 - i.val) * (denominator c).eval z ^ i.val) *
            (v i * q ^ i.val * a ^ (m - 1 - i.val)) := by ring
        _ = _ := by rw [dPowers]
    have h := congrArg (Polynomial.eval z) eq
    exact mul_left_cancel₀ cancel (by simpa only [factor] using h)
  funext i
  have coefficient (v : Fin m → ℝ) : (power v).coeff (m - 1 - i.val) = v i * q ^ i.val := by
    simp only [power, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      have different : m - 1 - j.val ≠ m - 1 - i.val := by
        intro equal
        apply ne
        apply Fin.ext
        have := i.isLt
        have := j.isLt
        omega
      simp [Ne.symm different]
    · simp
  have h := congrArg (fun poly : Polynomial ℝ => poly.coeff (m - 1 - i.val)) eqPower
  exact mul_right_cancel₀ (pow_ne_zero _ posExtinction.ne') (by simpa only [coefficient] using h)

/-- The similarity weights cancel across any full assignment. -/
theorem assignment_diagonal_cancellation {A : Type*} [Fintype A] (s : A → ℝ)
    (positive : ∀ i, 0 < s i) (k : A → A → ℝ) (perm : Equiv.Perm A) :
    (∏ i, diagonalConjugate s k (perm i) i) = ∏ i, k (perm i) i := by
  unfold diagonalConjugate
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have reindex : (∏ i, s (perm i)) = ∏ i, s i := Equiv.prod_comp perm s
  rw [reindex]
  exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun i _ => (positive i).ne')

/-- The local two-by-two strict inequalities of a nonnegative positive
definite symmetric matrix force a unique diagonal product optimum. -/
theorem diagonal_product_strict {A : Type*} [Fintype A] (b : A → A → ℝ)
    (nonnegative : ∀ i j, 0 ≤ b i j) (diag : ∀ i, 0 < b i i)
    (strictMinor : ∀ i j, i ≠ j → (b i j)^2 < b i i * b j j)
    (perm : Equiv.Perm A) (moved : ∃ i, perm i ≠ i) :
    (∏ i, b (perm i) i) < ∏ i, b i i := by
  classical
  have diagonalPositive : 0 < ∏ i, b i i := Finset.prod_pos fun i _ => diag i
  by_cases vanishes : ∃ i, b (perm i) i = 0
  · obtain ⟨i, hz⟩ := vanishes
    have zero : (∏ j, b (perm j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    rw [zero]
    exact diagonalPositive
  have positive (i : A) : 0 < b (perm i) i :=
    lt_of_le_of_ne (nonnegative _ _) (fun eq => vanishes ⟨i, eq.symm⟩)
  have compares (i : A) : b (perm i) i ^ 2 ≤ b (perm i) (perm i) * b i i := by
    by_cases eq : perm i = i
    · rw [eq, pow_two]
    · exact (strictMinor (perm i) i eq).le
  obtain ⟨i, unequal⟩ := moved
  have product : (∏ j, b (perm j) j ^ 2) < ∏ j, b (perm j) (perm j) * b j j :=
    Finset.prod_lt_prod₀ (fun j _ => pow_pos (positive j) _) (fun j _ => compares j)
      ⟨i, Finset.mem_univ i, strictMinor (perm i) i unequal⟩
  apply lt_of_pow_lt_pow_left₀ 2 diagonalPositive.le
  rw [Finset.prod_mul_distrib, Equiv.prod_comp perm (fun j => b j j)] at product
  simpa only [pow_two, Finset.prod_mul_distrib] using product

/-- Given a known nondegenerate refresh composition, only the correct symbol
has positive excess in its equal-input mixed transition row. -/
theorem equal_input_unique_excess {A : Type*} [DecidableEq A] (pi : A → ℝ)
    (rho : ℝ) (positive : 0 < rho) (nonnegative : ∀ b, 0 ≤ pi b)
    (belowOne : ∀ b, pi b < 1) (root observed : A) :
    pi observed < equalInputRow pi rho root observed ↔ root = observed := by
  by_cases eq : root = observed
  · simp only [equalInputRow, eq, ite_true, iff_true]
    nlinarith [mul_pos positive (sub_pos.mpr (belowOne observed))]
  · simp only [equalInputRow, eq, ite_false, zero_add, iff_false]
    nlinarith [mul_nonneg positive.le (nonnegative observed)]

end AlphabetWordChallenge
