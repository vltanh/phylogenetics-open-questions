module

public import BirthDeathDiversity.BetaGridDefs
public import BirthDeathDiversity.KernelQuadrature
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

set_option maxRecDepth 2000

namespace BirthDeathDiversity

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

theorem integerBetaNormalizer_eq (p q : ℕ) :
    beta ((p : ℝ) + 1) ((q : ℝ) + 1) = integerBetaNormalizer p q := by
  have harg : (p : ℝ) + 1 + ((q : ℝ) + 1) = ((p + q + 1 : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [beta, harg, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  rfl

theorem beta_polynomial_expansion (p q : ℕ) (x : ℝ) :
    x ^ p * (1 - x) ^ q = ∑ j ∈ Finset.range (q + 1),
      ((-1 : ℝ) ^ j * (q.choose j : ℝ)) * x ^ (p + j) := by
  rw [show (1 - x) = -x + 1 by ring, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one]
  rw [neg_pow, pow_add]
  ring

theorem beta_polynomial_integral (p q : ℕ) (a b : ℝ) :
    (∫ x in a..b, x ^ p * (1 - x) ^ q) = betaPrimitive p q b - betaPrimitive p q a := by
  have hfun : (fun x : ℝ => x ^ p * (1 - x) ^ q) =
      (fun x => ∑ j ∈ Finset.range (q + 1),
        ((-1 : ℝ) ^ j * (q.choose j : ℝ)) * x ^ (p + j)) := by
    funext x
    exact beta_polynomial_expansion p q x
  rw [hfun, intervalIntegral.integral_finsetSum]
  · unfold betaPrimitive
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  · intro j _
    exact (by fun_prop : Continuous (fun x : ℝ =>
      ((-1 : ℝ) ^ j * (q.choose j : ℝ)) * x ^ (p + j))).intervalIntegrable a b

theorem rank_pdf_polynomial {n k : ℕ} (hk : 2 ≤ k) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    betaPDFReal ((n - k : ℕ) + 1) k u =
      (1 / beta ((n - k : ℕ) + 1) k) * u ^ (n - k) * (1 - u) ^ (k - 1) := by
  by_cases hu : u = 1
  · subst u
    simp [betaPDFReal, zero_pow (by omega : k - 1 ≠ 0)]
  · have hlt : u < 1 := lt_of_le_of_ne hu1 hu
    rw [betaPDFReal, if_pos ⟨hu0, hlt⟩, add_sub_cancel_right]
    rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num]
    rw [Real.rpow_natCast, Real.rpow_natCast]

/-- The actual beta measure of a grid cell equals a finite factorial/polynomial
expression. No CDF or mass identity is assumed. -/
theorem rank_beta_cell_formula {n k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (rankAgeMeasure n k).real (Ioc a b) =
      betaCellMassFormula (n - k) (k - 1) a b := by
  have hα : (0 : ℝ) < (n - k : ℕ) + 1 := by positivity
  have hβ : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnonneg (u : ℝ) : 0 ≤ betaPDFReal ((n - k : ℕ) + 1) k u := by
    by_cases hu : 0 < u ∧ u < 1
    · exact (betaPDFReal_pos hu.1 hu.2 hα hβ).le
    · simp [betaPDFReal, hu]
  have hnorm : beta ((n - k : ℕ) + 1) k = integerBetaNormalizer (n - k) (k - 1) := by
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k))
    simpa only [hcast] using integerBetaNormalizer_eq (n - k) (k - 1)
  unfold rankAgeMeasure betaMeasure
  rw [withDensity_real_apply _ measurableSet_Ioc]
  unfold betaPDF
  rw [← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnonneg)
    (measurable_betaPDFReal _ _).aestronglyMeasurable]
  calc
    (∫ u in Ioc a b, betaPDFReal ((n - k : ℕ) + 1) k u) =
        ∫ u in Ioc a b, (1 / beta ((n - k : ℕ) + 1) k) *
          u ^ (n - k) * (1 - u) ^ (k - 1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact rank_pdf_polynomial hk (lt_of_le_of_lt ha hu.1) (hu.2.trans hb)
    _ = (1 / beta ((n - k : ℕ) + 1) k) *
        ∫ u in Ioc a b, u ^ (n - k) * (1 - u) ^ (k - 1) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u _
      ring
    _ = betaCellMassFormula (n - k) (k - 1) a b := by
      rw [← intervalIntegral.integral_of_le hab, beta_polynomial_integral, hnorm]
      unfold betaCellMassFormula
      ring

theorem uniform_rank_bin_formula {n k m i : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hi : i < m) :
    binMass (rankAgeMeasure n k) (uniformCut m) i =
      betaCellMassFormula (n - k) (k - 1) (uniformCut m i) (uniformCut m (i + 1)) := by
  apply rank_beta_cell_formula hk
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact uniformCut_monotone m (Nat.le_succ i)
  · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    have h := uniformCut_monotone m (by omega : i + 1 ≤ m)
    simpa [uniformCut, hm0] using h

end BirthDeathDiversity
