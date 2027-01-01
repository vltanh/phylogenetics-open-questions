module

public import NNISPRGap.Weights
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem enough {n N : ℕ} (q : Scale n) (hN : abundant q N) :
    0 < N ∧ 256*(n:ℝ)^2 ≤ gap q N := by
  unfold abundant at hN
  have hNs : 0 < (N:ℝ)*q.s := by
    linarith only [hN, one_le_pow₀ (n := 2) (scale_bounds q).1]
  refine ⟨Nat.cast_pos.mp (pos_of_mul_pos_left hNs q.spos.le), ?_⟩
  unfold gap
  linarith only [hN, sq_nonneg (n:ℝ), mul_le_mul_of_nonneg_left q.large hNs.le]

private theorem sample_log {n : ℕ} (q : Scale n) (h : q.s = Real.exp (-q.L)) (N : ℕ) :
    Real.log ((N:ℝ)+1) ≤ q.L + n + (N*q.s+1)/n := by
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (scale_bounds q).1
  have hs : 0 < N*q.s+1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) q.spos.le) zero_lt_one
  have hbase : ((N:ℝ)+1)*q.s ≤ N*q.s+1 := by
    linarith only [(scale_bounds q).2.2.2.2.1]
  have hslog : Real.log q.s = -q.L := by rw [h, Real.log_exp]
  have h₁ := Real.log_le_log (mul_pos (by positivity) q.spos) hbase
  rw [Real.log_mul (by positivity) q.spos.ne', hslog] at h₁
  have h₂ := Real.log_le_self (div_nonneg hs.le hn.le)
  rw [Real.log_div hs.ne' hn.ne'] at h₂
  linarith only [h₁, h₂, Real.log_le_self hn.le]

theorem log_budget {n N m : ℕ} (q : Scale n) (h : q.s = Real.exp (-q.L))
    (hm : m ≤ 2*n) (hN : abundant q N) :
    (m:ℝ)*(1 + Real.log ((N:ℝ)+1)) ≤ gap q N := by
  obtain ⟨hn, hL, _⟩ := scale_bounds q
  have hn' : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ hn (by decide)
  have hNs := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) q.spos.le
  unfold abundant at hN
  have hsize : 2*(n:ℝ) + 2*(n:ℝ)^2 + 2 ≤ N*q.s := by linarith only [hN, hn, hn']
  have hcost : 2*(n:ℝ)*q.L ≤ N*q.s*q.L/16 := by
    have h32 : 32*(n:ℝ) ≤ N*q.s := by linarith only [hN, hn, hn']
    linarith only [mul_le_mul_of_nonneg_right h32 hL.le]
  have hrest : 3*(N:ℝ)*q.s ≤ N*q.s*q.L/16 := by
    linarith only [mul_le_mul_of_nonneg_left q.large hNs, hNs]
  have hlog : 0 ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  calc
    _ ≤ 2 * (n:ℝ) * (1 + (q.L + n + (N*q.s+1)/n)) :=
      mul_le_mul (by exact_mod_cast hm) (add_le_add_right (sample_log q h N) _)
        (add_nonneg zero_le_one hlog) (by positivity)
    _ ≤ gap q N := by
      unfold gap
      linarith only [hsize, hcost, hrest, mul_div_cancel₀ (N*q.s+1) (zero_lt_one.trans_le hn).ne']

end NNISPRGap
