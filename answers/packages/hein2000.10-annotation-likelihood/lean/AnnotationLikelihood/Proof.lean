module

public import AnnotationLikelihood.Model

@[expose] public section

open Finset
open scoped BigOperators

namespace AnnotationLikelihood

universe uF uT uJ uX uY

variable {F : Type uF} {T : Type uT} {J : Type uJ} {X : Type uX} {Y : Type uY}

theorem reversible_branches [Fintype F]
    (π : F → ℝ) (Left Right Total : F → F → ℝ) (u v : F → ℝ)
    (detailed : ∀ a b, π a * Left a b = π b * Left b a)
    (compose : ∀ a b, Total a b = ∑ c, Left a c * Right c b) :
    twoBranches π Left Right u v = pairLikelihood π Total u v := by
  calc
    _ = ∑ r, ∑ a, ∑ b, π r * (Left r a * u a) * (Right r b * v b) := by
      simp only [twoBranches, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a, ∑ r, ∑ b, π r * (Left r a * u a) * (Right r b * v b) := sum_comm
    _ = ∑ a, ∑ b, ∑ r, π r * (Left r a * u a) * (Right r b * v b) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = pairLikelihood π Total u v := by
      simp only [pairLikelihood, compose, mul_sum, sum_mul]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
      calc
        _ = (π r * Left r a) * u a * Right r b * v b := by ring
        _ = _ := by rw [detailed]; ring

theorem unchanged_marginals [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ)
    (rows : ∀ a, (∑ b, P a b) = 1)
    (stationary : ∀ b, (∑ a, π a * P a b) = π b) :
    pairLikelihood π P u (fun _ => 1) = average π u ∧
      pairLikelihood π P (fun _ => 1) v = average π v := by
  constructor
  · simp only [pairLikelihood, average, mul_one]
    simp_rw [← mul_sum, rows, mul_one]
  · simp only [pairLikelihood, average, mul_one]
    rw [sum_comm]
    simp_rw [← sum_mul, stationary]

theorem posterior_sums_to_one [Fintype T] (ξ L : T → ℝ) (hSum : (∑ t, ξ t * L t) ≠ 0) :
    ∑ t, timePosterior ξ L t = 1 := by
  rw [show (∑ t, timePosterior ξ L t) = (∑ t, ξ t * L t) / (∑ t, ξ t * L t) by
    simp [timePosterior, sum_div]]
  exact div_self hSum

theorem mixture_factorization [Fintype T] (ξ L k : T → ℝ)
    (seqNull u v : ℝ) (h0 : seqNull ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0) :
    mixture ξ L k / (seqNull * u * v) =
      ((∑ t, ξ t * L t) / seqNull) * correction ξ L k u v := by
  have h : (∑ t, timePosterior ξ L t * k t) = mixture ξ L k / (∑ t, ξ t * L t) := by
    simp only [timePosterior, mixture, sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [correction, h]
  field_simp

theorem missing_cancels [Fintype T] (ξ L : T → ℝ) (hSum : (∑ t, ξ t * L t) ≠ 0)
    (μ : ℝ) (hμ : μ ≠ 0) :
    correction ξ L (fun _ => μ) μ 1 = 1 ∧
      correction ξ L (fun _ => μ) 1 μ = 1 := by
  simp [correction, ← sum_mul, posterior_sums_to_one ξ L hSum, hμ]

theorem mixed_spectrum [Fintype T] [Fintype J] (ξ L k : T → ℝ)
    (a b : J → ℝ) (decay : T → J → ℝ) (μ ν : ℝ) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hSum : (∑ t, ξ t * L t) ≠ 0)
    (spectral : ∀ t, k t = μ * ν + ∑ j, decay t j * a j * b j) :
    correction ξ L k μ ν = 1 +
      (∑ j, (∑ t, timePosterior ξ L t * decay t j) * a j * b j) / (μ * ν) := by
  have h : (∑ t, timePosterior ξ L t * k t) = μ * ν +
      ∑ j, (∑ t, timePosterior ξ L t * decay t j) * a j * b j := by
    simp_rw [spectral, mul_add, sum_add_distrib]
    rw [← sum_mul, posterior_sums_to_one ξ L hSum, one_mul]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_mul]
    exact sum_congr rfl fun t _ => by ring
  rw [correction, h, add_div, div_self (mul_ne_zero hμ hν)]

theorem spectral_bound [Fintype J] (m a b : J → ℝ) (bound : ℝ)
    (hb : 0 ≤ bound) (decay_bound : ∀ j, 0 ≤ m j ∧ m j ≤ bound) :
    |∑ j, m j * a j * b j| ≤
      bound * Real.sqrt ((∑ j, a j ^ 2) * (∑ j, b j ^ 2)) := by
  calc
    _ ≤ ∑ j, |m j * a j * b j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, bound * (|a j| * |b j|) := by
      apply sum_le_sum
      intro j _
      simp only [abs_mul, abs_of_nonneg (decay_bound j).1, mul_assoc]
      exact mul_le_mul_of_nonneg_right (decay_bound j).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = bound * (∑ j, |a j| * |b j|) := (mul_sum ..).symm
    _ ≤ bound * Real.sqrt ((∑ j, a j ^ 2) * (∑ j, b j ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hb
      simpa [sq_abs, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)] using
        (Real.sum_mul_le_sqrt_mul_sqrt univ (fun j => |a j|) (fun j => |b j|))

private theorem log_ratio_lower {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    r - s ≤ (if r = 0 then 0 else r * Real.log (r / s)) := by
  split_ifs with h
  · linarith
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hs hpos)) hr
    rw [Real.log_div hs.ne' h, mul_sub] at hlog
    have hquot : r * (s / r) = s := by field_simp
    rw [mul_sub, hquot, mul_one] at hlog
    rw [Real.log_div h hs.ne']
    linarith

theorem expected_log_evidence [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (nonneg : ∀ x y, 0 ≤ joint x y) (p_pos : ∀ x, 0 < p x) (q_pos : ∀ y, 0 < q y)
    (_p_marginal : ∀ x, (∑ y, joint x y) = p x)
    (q_marginal : ∀ y, (∑ x, joint x y) = q y)
    (psum : (∑ x, p x) = 1) (qsum : (∑ y, q y) = 1) :
    0 ≤ observationInformation joint p q := by
  have hzero : (∑ x, ∑ y, (joint x y - p x * q y)) = 0 := by
    have hjoint : (∑ x, ∑ y, joint x y) = 1 := by rw [sum_comm]; simp [q_marginal, qsum]
    simp_rw [sum_sub_distrib, ← mul_sum, qsum, mul_one]
    rw [hjoint, psum, sub_self]
  rw [← hzero]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    log_ratio_lower (nonneg x y) (mul_pos (p_pos x) (q_pos y))

end AnnotationLikelihood
