module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open Real

private theorem scale_exp_twenty : 16 * 100000 ≤ exp 20 := by
  have he : (5:ℝ)/2 ≤ exp 1 := by
    linarith only [quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)]
  calc
    _ ≤ (5/2:ℝ)^20 := by norm_num
    _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) he _
    _ = exp 20 := by rw [exp_one_pow]; norm_num

private theorem scale_mul_exp {c x y : ℝ} (hc : c ≤ 16 * 100000) (hx : 20 + x ≤ y) :
    c * exp x ≤ exp y := by
  calc
    _ ≤ exp 20 * exp x :=
      mul_le_mul_of_nonneg_right (hc.trans scale_exp_twenty) (exp_nonneg _)
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; exact hx

private theorem scale_ceiling {n : ℕ} {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ exp (L/100000)) :
    16 * (n:ℝ)^2 * exp (-L) * L ≤ exp (-L+L/20000) := by
  have hLexp : L ≤ 100000 * exp (L/100000) := by
    linarith only [add_one_le_exp (L/100000)]
  have hstep : 16 * (n:ℝ)^2 * L ≤ exp (L/20000) := by
    calc
      _ ≤ 16 * exp (L/100000)^2 * (100000 * exp (L/100000)) := by
        have hL0 : 0 ≤ L := by linarith only [hL]
        gcongr
      _ = 16 * 100000 * exp (L/100000 + L/100000 + L/100000) := by
        rw [exp_add, exp_add]
        ring
      _ ≤ _ := scale_mul_exp le_rfl (by linarith only [hL])
  rw [mul_right_comm, exp_add, mul_comm (exp (-L))]
  exact mul_le_mul_of_nonneg_right hstep (exp_nonneg _)

private theorem scale_error {n : ℕ} {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ exp (L/100000)) :
    2 * (n:ℝ) * (exp (-L+L/10000) + 3 * exp (-L+L/10000)^2 / exp (-L-L/10000)) ≤ 1 := by
  let z := exp (-L + 31 * (L/10000) / 10)
  have h₁ : (n:ℝ) * exp (-L+L/10000) ≤ z := by
    refine (mul_le_mul_of_nonneg_right h (exp_nonneg _)).trans ?_
    unfold z
    rw [← exp_add, exp_le_exp]
    linarith only [hL]
  have h₂ : (n:ℝ) * (exp (-L+L/10000)^2 / exp (-L-L/10000)) ≤ z := by
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    unfold z
    rw [pow_two, ← exp_add, ← exp_sub, ← exp_add, exp_le_exp]
    linarith only [hL]
  calc
    _ = 2 * ((n:ℝ) * exp (-L+L/10000)) +
        6 * ((n:ℝ) * (exp (-L+L/10000)^2 / exp (-L-L/10000))) := by ring
    _ ≤ 2 * z + 6 * z := by gcongr
    _ = 8 * z := by ring
    _ ≤ 1 := by
      rw [← exp_zero]
      exact scale_mul_exp (by norm_num) (by linarith only [hL])

/-- **Lemma 3** (`lem:scale`). Simultaneous exponential estimates controlling all branch coordinates. -/
theorem scale_exists {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧
      q.δ = Real.exp (-L-L/10000) ∧ q.T = Real.exp (-L+L/20000) ∧
      q.H = Real.exp (-L+L/10000) := by
  refine ⟨⟨exp (-L), L, exp (-L-L/10000), exp (-L+L/20000), exp (-L+L/10000), hn,
    ?_, exp_pos _, exp_pos _, ?_, ?_, ?_, ?_, ?_, scale_ceiling hL h, ?_,
    scale_error hL h, ?_, ?_, le_rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  · linarith only [hL]
  · exact exp_le_exp.mpr (by linarith only [hL])
  · exact exp_le_exp.mpr (by linarith only [hL])
  · calc
      _ ≤ 4 * exp (L/100000) * exp (-L+L/20000) := by gcongr
      _ ≤ _ := by
        rw [mul_assoc, ← exp_add]
        exact scale_mul_exp (by norm_num) (by linarith only [hL])
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4), mul_comm, ← exp_zero]
    exact scale_mul_exp (by norm_num) (by linarith only [hL])
  · refine (mul_le_mul_of_nonneg_right h (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith only [hL]
  · rw [pow_two, ← exp_add]
    exact scale_mul_exp (by norm_num) (by linarith only [hL])
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm]
    exact scale_mul_exp (by norm_num) (by linarith only [hL])
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3), mul_comm]
    exact scale_mul_exp (by norm_num) (by linarith only [hL])

end NNISPRGap
