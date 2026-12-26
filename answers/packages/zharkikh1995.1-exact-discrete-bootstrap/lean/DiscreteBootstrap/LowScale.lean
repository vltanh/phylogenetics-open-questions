import DiscreteBootstrap.ExactLaw

noncomputable section
open scoped BigOperators
open Polynomial
namespace DiscreteBootstrap

@[simp] theorem powerSum_cons (k : ℕ) (x : ℝ) (xs : List ℝ) :
    powerSum k (x :: xs) = x ^ k + powerSum k xs := by simp [powerSum]

@[simp] theorem elementary_zero (q : List ℝ) : elementary q 0 = 1 := by
  induction q with
  | nil => simp [elementary]
  | cons x xs ih => simp [elementary, ih]

theorem elementary_one (q : List ℝ) : elementary q 1 = powerSum 1 q := by
  induction q with
  | nil => simp [elementary, powerSum]
  | cons x xs ih => simp [elementary, ih, add_comm]

theorem two_elementary_two (q : List ℝ) :
    2 * elementary q 2 = (powerSum 1 q) ^ 2 - powerSum 2 q := by
  induction q with
  | nil => simp [elementary, powerSum]
  | cons x xs ih =>
      simp only [elementary, OfNat.ofNat_ne_zero, if_false,
        Nat.reduceSub, elementary_one, powerSum_cons, pow_one]
      nlinarith [ih]

theorem six_elementary_three (q : List ℝ) :
    6 * elementary q 3 = (powerSum 1 q) ^ 3 -
      3 * powerSum 1 q * powerSum 2 q + 2 * powerSum 3 q := by
  induction q with
  | nil => simp [elementary, powerSum]
  | cons x xs ih =>
      calc
        6 * elementary (x :: xs) 3 =
            6 * elementary xs 3 + 3 * x * (2 * elementary xs 2) := by
              simp only [elementary, OfNat.ofNat_ne_zero, if_false, Nat.reduceSub]
              ring
        _ = ((powerSum 1 xs) ^ 3 - 3 * powerSum 1 xs * powerSum 2 xs +
              2 * powerSum 3 xs) + 3 * x * ((powerSum 1 xs) ^ 2 - powerSum 2 xs) := by
              rw [ih, two_elementary_two]
        _ = _ := by simp only [powerSum_cons, pow_one]; ring

theorem rivals_cons (j : ℕ) (x : ℝ) (xs : List ℝ) :
    rivals j (x :: xs) = cap j x * rivals j xs := by simp [rivals]

theorem cap_one (x : ℝ) :
    cap 1 x = 1 + Polynomial.monomial 1 (Polynomial.monomial 1 x) := by
  norm_num [cap, Fin.sum_univ_succ, atom]

/-- When each rival may occur at most once, the coefficients are elementary symmetric sums. -/
theorem rivals_one_coeff (q : List ℝ) (s : ℕ) :
    (rivals 1 q).coeff s = Polynomial.monomial s (elementary q s) := by
  induction q generalizing s with
  | nil =>
      cases s <;> simp [rivals, elementary, Polynomial.coeff_one]
  | cons x xs ih =>
      rw [rivals_cons, cap_one, add_mul, one_mul, Polynomial.coeff_add]
      cases s with
      | zero => simp [ih, elementary, Polynomial.mul_coeff_zero]
      | succ s =>
          rw [Polynomial.coeff_monomial_mul]
          rw [ih, ih, Polynomial.monomial_mul_monomial]
          simp only [Nat.add_comm 1 s, elementary, Nat.succ_ne_zero,
            if_false, Nat.succ_sub_one]
          exact (map_add (Polynomial.monomial (s + 1)) _ _).symm

theorem rivals_coeff_zero (j : ℕ) (hj : 0 < j) (q : List ℝ) :
    (rivals j q).coeff 0 = 1 := by
  have h0j : (0 : ℕ) ≠ j := by omega
  induction q with
  | nil => simp [rivals]
  | cons x xs ih =>
      rw [rivals_cons, Polynomial.mul_coeff_zero, cap_coeff, ih]
      simp [h0j]

theorem rivals_coeff_one (j : ℕ) (hj : 2 ≤ j) (q : List ℝ) :
    (rivals j q).coeff 1 = Polynomial.C (powerSum 1 q) := by
  have hj0 : 0 < j := by omega
  have h0j : (0 : ℕ) ≠ j := by omega
  have h1j : (1 : ℕ) ≠ j := by omega
  have h1le : 1 ≤ j := by omega
  induction q with
  | nil => simp only [rivals, List.map_nil, List.prod_nil, Polynomial.coeff_one]; simp [powerSum]
  | cons x xs ih =>
      rw [rivals_cons, Polynomial.mul_coeff_one, cap_coeff, cap_coeff,
        ih, rivals_coeff_zero j hj0 xs]
      simp [h0j, h1j, h1le, Polynomial.C_add, add_comm]

private theorem mul_coeff_two (P Q : Poly2) :
    (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 +
      P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  norm_num [Finset.sum_range_succ]

theorem rivals_two_coeff_two (q : List ℝ) :
    (rivals 2 q).coeff 2 = Polynomial.C (elementary q 2) +
      Polynomial.monomial 1 (powerSum 2 q / 2) := by
  induction q with
  | nil => simp only [rivals, List.map_nil, List.prod_nil, Polynomial.coeff_one]; simp [elementary, powerSum]
  | cons x xs ih =>
      rw [rivals_cons, mul_coeff_two, ih,
        rivals_coeff_one 2 (by decide) xs, rivals_coeff_zero 2 (by decide) xs]
      norm_num [cap_coeff]
      simp only [← Polynomial.C_mul]
      ext h
      by_cases h0 : h = 0 <;> by_cases h1 : h = 1 <;>
        simp [Polynomial.coeff_monomial_apply, Polynomial.coeff_C, h0, h1,
          elementary, elementary_one, Polynomial.coeff_add,
          powerSum_cons] <;> ring

theorem response_one (p : ℝ) (q : List ℝ) : response 1 p q = p := by
  rw [response_coefficients]
  norm_num [Finset.sum_range_succ, coeff2, rivals_one_coeff, elementary_zero]

theorem response_two_raw (p : ℝ) (q : List ℝ) :
    response 2 p q = p ^ 2 + p * powerSum 1 q := by
  rw [response_coefficients]
  norm_num [Finset.sum_range_succ, coeff2, rivals_one_coeff, elementary_one,
    rivals_coeff_zero 2 (by decide)]
  ring

theorem response_three_raw (p : ℝ) (q : List ℝ) :
    response 3 p q = p ^ 3 + 3 * p ^ 2 * powerSum 1 q +
      2 * p * elementary q 2 := by
  rw [response_coefficients]
  norm_num [Finset.sum_range_succ, coeff2, rivals_one_coeff,
    rivals_coeff_one 2 (by decide), rivals_coeff_zero 3 (by decide)]
  ring

theorem response_four_raw (p : ℝ) (q : List ℝ) :
    response 4 p q = p ^ 4 + 4 * p ^ 3 * powerSum 1 q +
      3 * p ^ 2 * powerSum 2 q + 12 * p ^ 2 * elementary q 2 +
      6 * p * elementary q 3 := by
  rw [response_coefficients]
  norm_num [Finset.sum_range_succ, coeff2, rivals_one_coeff,
    rivals_two_coeff_two, rivals_coeff_one 3 (by decide),
    rivals_coeff_zero 4 (by decide)]
  ring

theorem response_two (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 2 p q = p := by
  have hs : powerSum 1 q = 1 - p := by linarith
  rw [response_two_raw, hs]
  ring

theorem response_three (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 3 p q = moment3 p (powerSum 2 q) := by
  have hs : powerSum 1 q = 1 - p := by linarith
  have he : elementary q 2 = ((powerSum 1 q) ^ 2 - powerSum 2 q) / 2 := by
    linarith [two_elementary_two q]
  rw [response_three_raw, he, hs]
  unfold moment3
  ring

theorem response_four (p : ℝ) (q : List ℝ) (hnorm : p + powerSum 1 q = 1) :
    response 4 p q = moment4 p (powerSum 2 q) (powerSum 3 q) := by
  have hs : powerSum 1 q = 1 - p := by linarith
  have he2 : elementary q 2 = ((powerSum 1 q) ^ 2 - powerSum 2 q) / 2 := by
    linarith [two_elementary_two q]
  have he3 : elementary q 3 = ((powerSum 1 q) ^ 3 -
      3 * powerSum 1 q * powerSum 2 q + 2 * powerSum 3 q) / 6 := by
    linarith [six_elementary_three q]
  rw [response_four_raw, he2, he3, hs]
  unfold moment4
  ring

theorem recover_square_sum (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    powerSum 2 q = 1 + p - p ^ 2 - response 3 p q / p := by
  rw [response_three p q hnorm]
  unfold moment3
  field_simp [hp]
  <;> ring

theorem recover_cube_sum (p : ℝ) (q : List ℝ)
    (hp : p ≠ 0) (hnorm : p + powerSum 1 q = 1) :
    powerSum 3 q = (response 4 p q - p - 3 * p ^ 2 + 5 * p ^ 3 -
      2 * p ^ 4 + 3 * p * powerSum 2 q) / (2 * p) := by
  rw [response_four p q hnorm]
  unfold moment4
  field_simp [hp]
  <;> ring

end DiscreteBootstrap
