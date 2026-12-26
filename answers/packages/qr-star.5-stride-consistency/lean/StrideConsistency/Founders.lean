module
public import StrideConsistency.Defs

@[expose] public section
open Classical Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

namespace StrideConsistency

theorem qr_rising (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * (j+1).ascFactorial k)
      ((k.factorial : ℝ)/a^k) := by
  have hr : ‖1-a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_left (a * k.factorial)
  rw [sub_sub_cancel, pow_succ] at h
  convert h using 1
  · ext j
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  · field_simp

theorem qr_falling (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    HasSum (fun j : ℕ => a * (1-a)^j * j.descFactorial k)
      ((k.factorial : ℝ)*(1-a)^k/a^k) := by
  have hr : ‖1-a‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h := (hasSum_descFactorial_mul_geometric_of_norm_lt_one k hr).mul_left a
  rw [sub_sub_cancel, pow_succ] at h
  convert h using 1
  · ext j
    ring
  · field_simp

theorem qr_raw_upper (k : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    (∑' j : ℕ, a * (1-a)^j * ((j:ℝ)+1)^k) ≤ (k.factorial : ℝ)/a^k := by
  have h := qr_rising k ha hb
  have hh : 0 ≤ 1-a := sub_nonneg.mpr hb
  have hle : ∀ j : ℕ, a * (1-a)^j * ((j:ℝ)+1)^k ≤
      a * (1-a)^j * (j+1).ascFactorial k := by
    intro j
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_succ_le_ascFactorial (j+1) k)
      (by positivity)
  rw [← h.tsum_eq]
  exact (Summable.of_nonneg_of_le (fun j => by positivity) hle h.summable).tsum_le_tsum hle h.summable


theorem qr_clean_lower (k m : ℕ) {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) :
    ((k.factorial : ℝ)/a^k) * (1 - (k + (k+1:ℝ)*m)*a) ≤
      ∑' j : ℕ, a * (1-a)^j * (j+1).descFactorial k *
        (1-a^2)^(m*(j+1)-k) := by
  have hu : 0 ≤ 1-a := by linarith
  have hv : 0 ≤ 1-a^2 := by nlinarith
  have h := (qr_falling k ha hb).sub ((qr_rising (k+1) ha hb).mul_right ((m:ℝ)*a^2))
  have hs : Summable (fun j : ℕ =>
      a * (1-a)^j * (j+1).descFactorial k * (1-a^2)^(m*(j+1)-k)) := by
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ (qr_rising k ha hb).summable
    intro j
    apply (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hv (by nlinarith : 1-a^2 ≤ 1) : (1-a^2)^(m*(j+1)-k) ≤ 1)).trans
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast
      (Nat.descFactorial_le_pow (j+1) k).trans (Nat.pow_succ_le_ascFactorial (j+1) k))
      (by positivity)
  refine le_trans ?_ (h.summable.tsum_le_tsum ?_ hs)
  · rw [h.tsum_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hp := one_add_mul_le_pow (by linarith : -2 ≤ -a) k
    rw [← sub_eq_add_neg (1:ℝ)] at hp
    have hl := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (k.factorial:ℝ)/a^k)
    field_simp at hl ⊢
    nlinarith
  · intro j
    have hm : (((m*(j+1)-k : ℕ) : ℝ)) ≤ (m:ℝ)*(j+1:ℝ) := by
      exact_mod_cast Nat.sub_le (m*(j+1)) k
    have hp := one_add_mul_le_pow (by nlinarith : -2 ≤ -(a^2)) (m*(j+1)-k)
    rw [← sub_eq_add_neg (1:ℝ)] at hp
    have hb' : 1 - (m:ℝ)*(j+1:ℝ)*a^2 ≤ (1-a^2)^(m*(j+1)-k) := by
      linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg a)]
    have hd : (j.descFactorial k:ℝ) ≤ (j+1).descFactorial k := by
      exact_mod_cast Nat.descFactorial_le k (Nat.le_succ j)
    have hr : (j.descFactorial k:ℝ)*(j+1:ℝ) ≤ (j+1).ascFactorial (k+1) := by
      have hr' := (Nat.descFactorial_le k (Nat.le_succ j)).trans (Nat.descFactorial_le_pow (j+1) k)
      exact_mod_cast (Nat.mul_le_mul_right (j+1) hr').trans
        (by rw [← pow_succ]; exact Nat.pow_succ_le_ascFactorial (j+1) (k+1))
    have hx := (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) (j.descFactorial k))).trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
    have hy := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (m:ℝ)*a^2)
    have hz : (j.descFactorial k:ℝ) - (j+1).ascFactorial (k+1) * ((m:ℝ)*a^2) ≤
        (j+1).descFactorial k * (1-a^2)^(m*(j+1)-k) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ a * (1-a)^j)]

end StrideConsistency
