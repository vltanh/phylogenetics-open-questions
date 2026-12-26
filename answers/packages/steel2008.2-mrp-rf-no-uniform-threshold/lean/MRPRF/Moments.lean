import MRPRF.Fitch

namespace MRPRF

noncomputable section
open scoped BigOperators
open MvPolynomial

@[simp] theorem weightEval_monomial (w : (Fin 2 →₀ ℕ) → ℝ)
    (e : Fin 2 →₀ ℕ) (c : ℝ) :
    weightEval w (monomial e c) = c * w e := by
  change Finsupp.lsum ℝ (fun e => w e • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (Finsupp.single e c) = c * w e
  rw [Finsupp.lsum_single]
  simp [mul_comm]

@[simp] theorem moment_monomial (e : Fin 2 →₀ ℕ) (c : ℝ) :
    moment (monomial e c) = c * momentWeight (e 0) (e 1) :=
  weightEval_monomial _ _ _

@[simp] theorem rawMoment_monomial (e : Fin 2 →₀ ℕ) (c : ℝ) :
    rawMoment (monomial e c) = c * rawWeight (e 0) (e 1) :=
  weightEval_monomial _ _ _

/-- Finite counterpart of the beta-integral identity.  This is the step which
allows arbitrary extra leaves to be summed out without invoking analysis. -/
theorem moment_weight_pascal (a b : ℕ) :
    momentWeight (a + 1) b + momentWeight a (b + 1) = momentWeight a b := by
  unfold momentWeight
  rw [show a + 1 + b + 2 = (a + b + 2) + 1 by omega,
    show a + (b + 1) + 2 = (a + b + 2) + 1 by omega]
  simp only [oddFact, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hp : (2 : ℝ) ^ (a + b + 2) ≠ 0 := by positivity
  have hf : ((a + b + 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hp, hf]
  ring

/-- Multiplication by X+Y leaves the finite moment unchanged. -/
theorem moment_lift (p : Poly) : moment ((x + y) * p) = moment p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
      simp only [add_mul, map_add, x, y, MvPolynomial.X,
        monomial_mul_monomial, moment_monomial, one_mul,
        Finsupp.add_apply, Finsupp.single_apply]
      norm_num
      simpa only [mul_add, Nat.add_comm] using
        congrArg (fun z : ℝ => c * z) (moment_weight_pascal (e 0) (e 1))
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

theorem moment_lift_pow (p : Poly) (k : ℕ) :
    moment ((x + y) ^ k * p) = moment p := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        moment ((x + y) ^ (k + 1) * p) =
            moment ((x + y) * ((x + y) ^ k * p)) := by congr 1 <;> ring
        _ = moment ((x + y) ^ k * p) := moment_lift _
        _ = moment p := ih

@[simp] theorem moment_xy (a b : ℕ) :
    moment (x ^ a * y ^ b) = momentWeight a b := by
  simp [x, y, X_pow_eq_monomial, monomial_mul_monomial,
    moment_monomial, Finsupp.add_apply, Finsupp.single_apply]

@[simp] theorem raw_weight_shift (a b : ℕ) :
    rawWeight (a + 2) (b + 2) = momentWeight a b := by
  have h : a + 2 + (b + 2) - 2 = a + b + 2 := by omega
  simp [rawWeight, momentWeight, h]

/-- Explicit agreement of the raw split-size functional with the shifted one;
this is a theorem, not a redefinition of the uniform Fitch gap. -/
theorem rawMoment_shift (p : Poly) :
    rawMoment (x ^ 2 * y ^ 2 * p) = moment p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
      simp [x, y, X_pow_eq_monomial, monomial_mul_monomial,
        rawMoment_monomial, moment_monomial, Finsupp.add_apply,
        Finsupp.single_apply, add_comm, add_left_comm, add_assoc]
      exact Or.inl (by simpa only [Nat.add_comm] using raw_weight_shift (e 0) (e 1))
  | add p q hp hq => simp only [mul_add, map_add, hp, hq]

/-- Adjacent double factorials give a strictly positive moment for every k. -/
theorem moment_diagonal_difference (k : ℕ) :
    momentWeight (k + 2) k + momentWeight k (k + 2) -
      momentWeight (k + 1) (k + 1) - momentWeight (k + 1) (k + 1) =
      positiveMoment k := by
  unfold momentWeight positiveMoment
  rw [show k + 2 + k + 2 = 2 * k + 4 by omega,
    show k + (k + 2) + 2 = 2 * k + 4 by omega,
    show k + 1 + (k + 1) + 2 = 2 * k + 4 by omega]
  simp only [show k + 2 + 1 = (k + 1) + 1 + 1 by omega,
    oddFact, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [show 2 * k + 4 = (2 * k + 2) + 2 by omega, pow_add]
  norm_num
  have hp : (2 : ℝ) ^ (2 * k + 2) ≠ 0 := by positivity
  have hf : (((2 * k + 2 + 2).factorial) : ℝ) ≠ 0 := by positivity
  field_simp [hp, hf]
  ring

theorem moment_positive_basis (k : ℕ) :
    moment ((x * y) ^ k * (x - y) ^ 2) = positiveMoment k := by
  have hpoly : (x * y) ^ k * (x - y) ^ 2 =
      x ^ (k + 2) * y ^ k + x ^ k * y ^ (k + 2) -
      x ^ (k + 1) * y ^ (k + 1) - x ^ (k + 1) * y ^ (k + 1) := by
    rw [mul_pow]
    ring
  rw [hpoly]
  simpa only [map_add, map_sub, moment_xy] using moment_diagonal_difference k

@[simp] theorem positive_moment_zero : positiveMoment 0 = 1 / 32 := by
  norm_num [positiveMoment, oddFact]

theorem positive_moment_nonneg (k : ℕ) : 0 ≤ positiveMoment k := by
  unfold positiveMoment
  positivity

@[simp] theorem cross_moment_zero (k : ℕ) : crossMoment 0 k = 0 := by
  simp [crossMoment, evenCore]

/-- All cross moments are sums of the explicit positive basis moments. -/
theorem cross_moment_succ (r k : ℕ) :
    crossMoment (r + 1) k = positiveMoment k + crossMoment r (k + 1) := by
  have hpoly : (x * y) ^ k * (x - y) * evenCore (r + 1) =
      (x + y) ^ (2 * r) * ((x * y) ^ k * (x - y) ^ 2) +
      (x * y) ^ (k + 1) * (x - y) * evenCore r := by
    simp only [evenCore, pow_succ]
    ring
  unfold crossMoment
  rw [hpoly, map_add, moment_lift_pow, moment_positive_basis]

theorem cross_moment_closed (r k : ℕ) :
    crossMoment r k = ∑ i ∈ Finset.range r, positiveMoment (k + i) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
      rw [cross_moment_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hs : (∑ i ∈ Finset.range r, positiveMoment (k + 1 + i)) =
          ∑ i ∈ Finset.range r, positiveMoment (k + (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i _
        congr 1 <;> omega
      rw [hs]
      ring

theorem cross_moment_nonneg (r k : ℕ) : 0 ≤ crossMoment r k := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
      rw [cross_moment_succ]
      exact add_nonneg (positive_moment_nonneg _) (ih _)

@[simp] theorem pair_moment_zero (s k : ℕ) : pairMoment 0 s k = 0 := by
  simp [pairMoment, evenCore]

/-- Exact finite recurrence for the weighted-character expression. -/
theorem pair_moment_succ (r s k : ℕ) :
    pairMoment (r + 1) s k = crossMoment s k + pairMoment r s (k + 1) := by
  have hpoly : (x * y) ^ k * evenCore (r + 1) * evenCore s =
      (x + y) ^ (2 * r) * ((x * y) ^ k * (x - y) * evenCore s) +
      (x * y) ^ (k + 1) * evenCore r * evenCore s := by
    simp only [evenCore, pow_succ]
    ring
  unfold pairMoment crossMoment
  rw [hpoly, map_add, moment_lift_pow]

theorem pair_moment_closed (r s k : ℕ) :
    pairMoment r s k =
      ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s, positiveMoment (k + i + j) := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
      rw [pair_moment_succ, cross_moment_closed, ih]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hs : (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
          positiveMoment (k + 1 + i + j)) =
          ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range s,
            positiveMoment (k + (i + 1) + j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        congr 1 <;> omega
      rw [hs]
      ring

theorem pair_moment_nonneg (r s k : ℕ) : 0 ≤ pairMoment r s k := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
      rw [pair_moment_succ]
      exact add_nonneg (cross_moment_nonneg _ _) (ih _)

/-- The 36-case Fitch sum, weighted by actual split counts, has at least the
positive six-leaf contribution, for every even side size. -/
theorem pair_moment_lower (r s : ℕ) : 1 / 32 ≤ pairMoment (r + 1) (s + 1) 0 := by
  rw [pair_moment_succ, cross_moment_succ, positive_moment_zero]
  have h₁ := cross_moment_nonneg s 1
  have h₂ := pair_moment_nonneg r (s + 1) 1
  linarith

theorem uniform_gap_moment (r : ℕ) :
    uniformGap r = centralRatio (4 * r + 4) / 2 * pairMoment (r + 1) (r + 1) 0 := by
  unfold uniformGap
  rw [show 2 * r + 2 = 2 * (r + 1) by omega, even_nni_character,
    rawMoment_shift]
  simp only [pairMoment, pow_zero, one_mul, pow_two]

/-- Complete positive closed form of the directly defined weighted Fitch sum. -/
theorem uniform_gap_closed (r : ℕ) :
    uniformGap r = centralRatio (4 * r + 4) / 2 *
      (∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
        positiveMoment (i + j)) := by
  rw [uniform_gap_moment, pair_moment_closed]
  simp only [Nat.zero_add]

end

end MRPRF
