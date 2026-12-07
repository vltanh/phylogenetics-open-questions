module

public import CriticalIndel.Defs
import all CriticalIndel.Defs

public section

open CriticalIndel
open scoped BigOperators

namespace CriticalIndelChallenge

/-- The critical generator annihilates length and sends its square to twice the birth intensity. -/
theorem critical_generator_increments (a n : ℝ) :
    a * n * ((n + 1) - n) + a * n * ((n - 1) - n) = 0 ∧
    a * n * ((n + 1)^2 - n^2) + a * n * ((n - 1)^2 - n^2) = 2 * a * n := by
  constructor <;> ring

/-- Positive root counts make the critical mean and variance determine the scaled depth. -/
theorem critical_length_inverse (m n h k : ℝ) (positive : 0 < m)
    (sameMoments : criticalMoments m h = criticalMoments n k) :
    m = n ∧ h = k := by
  have root : m = n := congrArg Prod.fst sameMoments
  subst n
  refine ⟨rfl, ?_⟩
  have moment : 2 * m * h = 2 * m * k := congrArg Prod.snd sameMoments
  exact mul_left_cancel₀ (show 2 * m ≠ 0 by positivity) moment

/-- For a finite conditional law, the two daughter mean counts equal the
ancestral count. Conditional independence then makes their covariance
equal to the ancestral variance. -/
theorem critical_pair_covariance {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]
    (weights ancestor : I → ℝ) (left : I → L → ℝ) (right : I → R → ℝ)
    (leftSize : L → ℝ) (rightSize : R → ℝ) (m h : ℝ)
    (leftMean : ∀ i, branchMean (left i) leftSize = ancestor i)
    (rightMean : ∀ i, branchMean (right i) rightSize = ancestor i)
    (ancestorMean : branchMean weights ancestor = m)
    (ancestorVariance : (∑ i, weights i * (ancestor i)^2) - m^2 = 2 * m * h) :
    branchCrossMoment weights left right leftSize rightSize -
      branchMean weights (fun i => branchMean (left i) leftSize) *
      branchMean weights (fun i => branchMean (right i) rightSize) = 2 * m * h := by
  have conditional (i : I) :
      (∑ a, ∑ b, left i a * right i b * (leftSize a * rightSize b)) =
        branchMean (left i) leftSize * branchMean (right i) rightSize := by
    unfold branchMean
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  unfold branchCrossMoment
  simp_rw [conditional, leftMean, rightMean, ancestorMean, ← pow_two]
  exact ancestorVariance

/-- The interior count formula has at most one positive attenuation. -/
theorem unique_positive_attenuation (b c a u v : ℝ)
    (posB : 0 < b) (posA : 0 < a) (posU : 0 < u) (posV : 0 < v)
    (first : b * u^2 + c * u - a = 0) (second : b * v^2 + c * v - a = 0) :
    u = v := by
  have product : (u - v) * (b * (u + v) + c) = 0 := by
    linear_combination first - second
  rcases mul_eq_zero.mp product with eq | eq
  · exact sub_eq_zero.mp eq
  · have negative : -b * u * v - a = 0 := by linear_combination first - u * eq
    nlinarith [mul_pos (mul_pos posB posU) posV]

/-- The observable coefficient polynomial determines every root-position coefficient. -/
theorem critical_order_polynomial_injective (m : ℕ) (h : ℝ) (positive : 0 < h) :
    Function.Injective (orderedPolynomial m h) := by
  classical
  intro left right eq
  let q : ℝ := h / (1 + h)
  have qPositive : 0 < q := div_pos positive (by positivity)
  let power (v : Fin m → ℝ) : Polynomial ℝ :=
    ∑ i, Polynomial.C (v i * q ^ i.val) * Polynomial.X ^ (m - 1 - i.val)
  let good : Set ℝ := {a | 1 - h + a * h ≠ 0}
  have infinite : good.Infinite := by
    have bad (a : ℝ) (ha : a ∈ goodᶜ) : a ∈ ({(h - 1) / h} : Set ℝ) := by
      have zero : 1 - h + a * h = 0 := by simpa [good] using ha
      exact Set.mem_singleton_iff.mpr ((eq_div_iff positive.ne').mpr (by linarith))
    have finite : (goodᶜ).Finite := (Set.finite_singleton _).subset (fun a ha => bad a ha)
    simpa using finite.infinite_compl
  have eqPower : power left = power right := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine infinite.mono fun a ha => ?_
    change 1 - h + a * h ≠ 0 at ha
    let d := 1 - h + a * h
    have hd : d ≠ 0 := ha
    let z := (a * (1 + h) - h) / d
    have dz : d * z = a * (1 + h) - h := by
      unfold z
      field_simp
    have divD : (denominator h).eval z = 1 / d := by
      apply (eq_div_iff hd).mpr
      simp only [denominator, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
      dsimp [d] at dz ⊢
      linear_combination (-h) * dz
    have evalN : (numerator h).eval z = a * (denominator h).eval z := by
      simp only [numerator, denominator, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X]
      dsimp [d] at dz
      linear_combination dz
    have cancel : (denominator h).eval z ^ (m - 1) ≠ 0 := by
      rw [divD]
      exact pow_ne_zero _ (div_ne_zero one_ne_zero hd)
    have factor (v : Fin m → ℝ) :
        (orderedPolynomial m h v).eval z =
          (denominator h).eval z ^ (m - 1) * (power v).eval a := by
      simp only [orderedPolynomial, power, ← show q = h / (1 + h) from rfl, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, evalN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have sum_exp : m - 1 - i.val + i.val = m - 1 := by have := i.isLt; omega
      have dPowers : (denominator h).eval z ^ (m - 1 - i.val) *
          (denominator h).eval z ^ i.val = (denominator h).eval z ^ (m - 1) := by
        rw [← pow_add, sum_exp]
      rw [mul_pow]
      calc
        _ = ((denominator h).eval z ^ (m - 1 - i.val) * (denominator h).eval z ^ i.val) *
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
  exact mul_right_cancel₀ (pow_ne_zero _ qPositive.ne') (by simpa only [coefficient] using h)

end CriticalIndelChallenge
