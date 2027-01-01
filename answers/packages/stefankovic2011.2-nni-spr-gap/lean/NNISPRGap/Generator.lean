module

public import NNISPRGap.Source
public import NNISPRGap.BasicEstimates
public import NNISPRGap.Parameters

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem jump_error {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (3/4)) :
    jump t ∈ Set.Icc (0:ℝ) (3/4) ∧ jump t ≤ t ∧ |jump t - t| ≤ 2*t^2 := by
  have harg : |-4*t/3| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hsmall : Real.exp (-4*t/3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht.1])
  have hlin := Real.add_one_le_exp (-4*t/3)
  have herr := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le harg)).2
  unfold jump
  refine ⟨⟨?_, ?_⟩, ?_, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [hsmall, Real.exp_nonneg (-4*t/3), hlin, herr, sq_nonneg t]

theorem edge_errors {E X R : Type} [Fintype E] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n) (S : Component E D) :
    legal (edgeLaw S q.s) ∧ total (edgeLaw S q.s) ≤ q.H ∧
    ∀ e, |edgeLaw S q.s e - q.s*S.coeff e| ≤ 2*q.H^2 := by
  obtain ⟨hn, _, _, hTH, hs, _⟩ := scale_bounds q
  have hlen (e : E) : q.s*S.coeff e ≤ 3*q.s := by
    linarith only [mul_le_mul_of_nonneg_left (S.range e).2 q.spos.le]
  have harg (e : E) : q.s*S.coeff e ∈ Set.Icc (0:ℝ) (3/4) :=
    ⟨mul_nonneg q.spos.le (zero_le_one.trans (S.range e).1), by linarith only [hlen e, hs]⟩
  have hns := le_mul_of_one_le_left q.spos.le hn
  have hscale : 6 * (n:ℝ) * q.s ≤ q.H := by
    have hnL : 1 ≤ (n:ℝ) * q.L :=
      one_le_mul_of_one_le_of_one_le hn (by linarith only [q.large])
    have hprod := le_mul_of_one_le_right (q.spos.le.trans hns) hnL
    linarith only [hprod, q.ceiling, hTH, hns, q.spos]
  refine ⟨fun e => (jump_error (harg e)).1, ?_, fun e => ?_⟩
  · calc
      _ ≤ ∑ _ : E, 3*q.s :=
        Finset.sum_le_sum fun e _ => (jump_error (harg e)).2.1.trans (hlen e)
      _ ≤ 6 * (n:ℝ) * q.s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hm' : (Fintype.card E:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hm
        linarith only [mul_le_mul_of_nonneg_right hm' q.spos.le]
      _ ≤ q.H := hscale
  · have he : q.s*S.coeff e ≤ q.H := by linarith only [hlen e, hns, q.spos, hscale]
    exact (jump_error (harg e)).2.2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (harg e).1 he _) (by norm_num))

theorem tiny_noise {n : ℕ} (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L)
    (h : (n:ℝ) ≤ Real.exp (L/100000)) :
    ∃ q : Scale n, q.s = Real.exp (-L) ∧ q.L = L ∧ 100000 * (n:ℝ) * q.H^2 ≤ q.s := by
  obtain ⟨q, hs, hl, _, _, hH⟩ := scale_exists hn hL h
  have he : 100000 ≤ Real.exp 20 := by
    have hbase : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
    calc
      _ ≤ (2:ℝ)^20 := by norm_num
      _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) hbase _
      _ = Real.exp 20 := by rw [Real.exp_one_pow]; norm_num
  refine ⟨q, hs, hl, ?_⟩
  rw [hH, hs]
  calc
    _ ≤ Real.exp 20 * Real.exp (L/100000) * Real.exp (-L+L/10000)^2 := by gcongr
    _ ≤ _ := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hL]

end NNISPRGap
