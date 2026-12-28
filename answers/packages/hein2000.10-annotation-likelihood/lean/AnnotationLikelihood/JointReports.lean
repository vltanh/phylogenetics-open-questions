module

public import AnnotationLikelihood.Proof

@[expose] public section

open Finset
open scoped BigOperators

namespace AnnotationLikelihood

universe uF uT uJ uX uY

variable {F : Type uF} {T : Type uT} {J : Type uJ} {X : Type uX} {Y : Type uY}

theorem reversible_kernel_self_adjoint [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ)
    (detailed : ∀ a b, π a * P a b = π b * P b a) :
    pairLikelihood π P u v = pairLikelihood π P v u := by
  unfold pairLikelihood
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  calc
    _ = (π a * P a b) * u a * v b := by ring
    _ = _ := by rw [detailed]; ring

theorem mixed_report_marginals [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hSum : (∑ t, ξ t * L t) ≠ 0)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y) :
    (∀ x, (∑ y, mixedReports ξ L reports x y) = p x) ∧
    (∀ y, (∑ x, mixedReports ξ L reports x y) = q y) := by
  constructor
  · intro x
    simp only [mixedReports]
    rw [sum_comm]
    simp_rw [← mul_sum, hp, ← sum_mul, posterior_sums_to_one ξ L hSum, one_mul]
  · intro y
    simp only [mixedReports]
    rw [sum_comm]
    simp_rw [← mul_sum, hq, ← sum_mul, posterior_sums_to_one ξ L hSum, one_mul]

theorem predictive_reports_sum_to_one [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (x : X)
    (hSum : (∑ t, ξ t * L t) ≠ 0) (hx : p x ≠ 0)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y) :
    (∑ y, mixedReports ξ L reports x y / p x) = 1 := by
  rw [← sum_div, (mixed_report_marginals ξ L reports p q hSum hp hq).1 x, div_self hx]

theorem mixed_expected_log_evidence [Fintype T] [Fintype X] [Fintype Y]
    (ξ L : T → ℝ) (reports : T → X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hSum : 0 < ∑ t, ξ t * L t) (hξ : ∀ t, 0 ≤ ξ t) (hL : ∀ t, 0 ≤ L t)
    (hR : ∀ t x y, 0 ≤ reports t x y)
    (hp : ∀ t x, (∑ y, reports t x y) = p x)
    (hq : ∀ t y, (∑ x, reports t x y) = q y)
    (hP : ∀ x, 0 < p x) (hQ : ∀ y, 0 < q y)
    (psum : (∑ x, p x) = 1) (qsum : (∑ y, q y) = 1) :
    0 ≤ observationInformation (mixedReports ξ L reports) p q := by
  obtain ⟨hpm, hqm⟩ := mixed_report_marginals ξ L reports p q hSum.ne' hp hq
  apply expected_log_evidence _ p q _ hP hQ hpm hqm psum qsum
  intro x y
  exact sum_nonneg (fun t _ => mul_nonneg
    (div_nonneg (mul_nonneg (hξ t) (hL t)) hSum.le) (hR t x y))

theorem bayes_factor_calibration [Fintype X] (alternative null : X → ℝ)
    (hAC : ∀ x, null x = 0 → alternative x = 0) (hA : ∑ x, alternative x = 1) :
    (∑ x, null x * (alternative x / null x)) = 1 := by
  rw [← hA]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : null x = 0
  · simp [hx, hAC x hx]
  · field_simp

end AnnotationLikelihood
