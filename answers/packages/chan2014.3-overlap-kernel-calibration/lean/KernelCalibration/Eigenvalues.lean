import KernelCalibration.Convolution

noncomputable section

namespace KernelCalibration
open scoped BigOperators
open Polynomial

private def enumerator {k : ℕ} (a : Word k) : Polynomial ℝ :=
  ∑ w : Word k, C (character a w) * X ^ degree w

private theorem degree_as_sum {k : ℕ} (w : Word k) :
    degree w = ∑ i : Fin k, if w i = 0 then 0 else 1 := by
  classical
  unfold degree
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [ne_eq, ite_not]

private theorem local_enumerator (a : Base) :
    (∑ b : Base, C (baseSign a b) * (X : Polynomial ℝ) ^ (if b = 0 then 0 else 1)) =
      if a = 0 then 1 + C 3 * X else 1 + C (-1) * X := by
  fin_cases a <;> norm_num [baseSign, Fin.sum_univ_succ, Polynomial.C_ofNat] <;> ring

private theorem enumerator_product {k : ℕ} (a : Word k) :
    enumerator a = (1 + C 3 * X) ^ (k - degree a) *
      (1 + C (-1) * X) ^ degree a := by
  classical
  have tensor : enumerator a = ∏ i : Fin k,
      ∑ b : Base, C (baseSign (a i) b) * (X : Polynomial ℝ) ^ (if b = 0 then 0 else 1) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [enumerator, character, degree_as_sum, map_prod,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [tensor]
  simp_rw [local_enumerator]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter fun i : Fin k => a i = 0).card = k - degree a := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i => a i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    exact Nat.eq_sub_of_add_eq hh
  simp [hc, degree]

private theorem binomial_coefficient (c : ℝ) (n d : ℕ) :
    (((1 : Polynomial ℝ) + C c * X)^n).coeff d = (n.choose d : ℝ) * c^d := by
  have hh := Polynomial.comp_C_mul_X_coeff (p := (1 + X : Polynomial ℝ)^n)
    (r := c) (n := d)
  simpa [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.coeff_one_add_X_pow] using hh

private theorem enumerator_coefficient {k : ℕ} (a : Word k) (d : ℕ) :
    (enumerator a).coeff d = ∑ s ∈ Finset.range (d+1),
      (-1 : ℝ)^s * 3^(d-s) * ((degree a).choose s : ℝ) *
        ((k-degree a).choose (d-s) : ℝ) := by
  rw [enumerator_product, mul_comm, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [binomial_coefficient]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem ball_eigenvalue_krawtchouk {k : ℕ} (r : ℕ) (a : Word k) :
    ballEigenvalue r a = krawtchoukBall k r (degree a) := by
  have hc : (∑ d ∈ Finset.range (r+1), (enumerator a).coeff d) =
      ballEigenvalue r a := by
    unfold enumerator
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [Finset.sum_comm]
    unfold ballEigenvalue
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : degree w ≤ r
    · simp [ball, hw, Finset.sum_ite_eq, Nat.lt_succ_iff, eq_comm]
    · simp [ball, hw, Finset.sum_ite_eq, Nat.lt_succ_iff, eq_comm]
  rw [← hc]
  simp only [enumerator_coefficient, krawtchoukBall]

theorem word_weight_multiplicity (k j : ℕ) :
    (∑ a : Word k, if degree a = j then (1 : ℝ) else 0) =
      (k.choose j : ℝ) * 3^j := by
  have hh := congrArg (fun p : Polynomial ℝ => p.coeff j) (enumerator_product (zeroWord k))
  have hz : degree (zeroWord k) = 0 := (degree_zero_iff _).mpr rfl
  simp only [hz, Nat.sub_zero, pow_zero, mul_one, binomial_coefficient] at hh
  simpa [enumerator, character_zero, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, eq_comm] using hh

theorem mismatch_weight_closed (k r N j : ℕ) :
    mismatchWeight k r N j = (N : ℝ) / mass k *
      (k.choose j : ℝ) * 3^j * (krawtchoukBall k r j)^2 := by
  unfold mismatchWeight
  simp_rw [ball_eigenvalue_krawtchouk]
  have hs : (∑ a : Word k,
      if degree a = j then (krawtchoukBall k r (degree a))^2 else 0) =
      (∑ a : Word k, if degree a = j then (1 : ℝ) else 0) *
        (krawtchoukBall k r j)^2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs with ha <;> simp_all
  rw [hs, word_weight_multiplicity]
  ring

theorem mismatch_weight_nonnegative (k r N j : ℕ) :
    0 ≤ mismatchWeight k r N j := by
  rw [mismatch_weight_closed]
  have hm := mass_pos k
  positivity

theorem mismatch_polynomial {L k : ℕ} (h : k ≤ L) (r : ℕ) (ρ : ℝ) :
    convolutionMoment h (ball r) ρ =
      curve (fun j : Fin (k+1) => mismatchWeight k r (L-k+1) j.val) ρ := by
  rw [mismatch_moment_formula]
  unfold curve mismatchWeight
  have regroup := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Word k))) (t := Finset.range (k+1))
    (g := @degree k) (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (degree_le a)))
    (fun a => (ballEigenvalue r a)^2 * (1-ρ^degree a))
  rw [← regroup]
  simp_rw [Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with ha <;> simp_all <;> ring

end KernelCalibration
