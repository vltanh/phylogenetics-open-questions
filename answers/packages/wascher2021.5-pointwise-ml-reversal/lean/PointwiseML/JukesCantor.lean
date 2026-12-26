module

public import PointwiseML.Defs

@[expose] public section

namespace PointwiseML

noncomputable section

/-- Lemma 2.1: literal pruning gives the positive quartet polynomial. -/
theorem agreement_polynomial (a b c d e : ℝ) :
    agreement a b c d e = agreementPolynomial a b c d e := by
  simp [agreement, jcTransition, Fin.sum_univ_succ, agreementPolynomial,
    quadraticCoefficient, cubicCoefficient, quarticCoefficient]
  ring

theorem agreement_positive {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    0 < agreement a b c d e := by
  rw [agreement_polynomial]
  unfold agreementPolynomial quadraticCoefficient cubicCoefficient quarticCoefficient
  positivity

theorem agreement_le_one {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    agreement a b c d e ≤ 1 := by
  have : 0 ≤ e := he
  rw [agreement_polynomial]
  unfold agreementPolynomial quadraticCoefficient cubicCoefficient quarticCoefficient
  calc
    (1 + (3 * (a * b + c * d) + 3 * e * (a + b) * (c + d)) +
        6 * e * (a * b * c + a * b * d + a * c * d + b * c * d) +
        (9 + 12 * e) * a * b * c * d) / 64 ≤
      (1 + (3 * (1 * 1 + 1 * 1) + 3 * 1 * (1 + 1) * (1 + 1)) +
        6 * 1 * (1 * 1 * 1 + 1 * 1 * 1 + 1 * 1 * 1 + 1 * 1 * 1) +
        (9 + 12 * 1) * 1 * 1 * 1 * 1) / 64 := by gcongr
    _ = 1 := by norm_num

lemma transition_nonnegative {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (x y : DNA) :
    0 ≤ jcTransition a x y := by
  unfold jcTransition
  split_ifs <;> linarith

lemma fidelity_le_diagonal {a : ℝ} (ha1 : a ≤ 1) :
    a ≤ jcTransition a 0 0 := by
  simp [jcTransition]
  linarith

/-- The all-retained-edge term lower bounds agreement. -/
theorem agreement_retention_bound {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1) (hd1 : d ≤ 1) (he1 : e ≤ 1) :
    a * b * e * c * d ≤ agreement a b c d e := by
  have hn (x y : DNA) :
      0 ≤ jcTransition a x 0 * jcTransition b x 0 * jcTransition e x y *
        jcTransition c y 0 * jcTransition d y 0 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (transition_nonnegative ha ha1 _ _) (transition_nonnegative hb hb1 _ _))
      (transition_nonnegative he he1 _ _)) (transition_nonnegative hc hc1 _ _))
      (transition_nonnegative hd hd1 _ _)
  have hda := fidelity_le_diagonal ha1
  have hdb := fidelity_le_diagonal hb1
  have hdc := fidelity_le_diagonal hc1
  have hdd := fidelity_le_diagonal hd1
  have hde := fidelity_le_diagonal he1
  have : 0 ≤ jcTransition a 0 0 := ha.trans hda
  have : 0 ≤ jcTransition b 0 0 := hb.trans hdb
  have : 0 ≤ jcTransition c 0 0 := hc.trans hdc
  have : 0 ≤ jcTransition d 0 0 := hd.trans hdd
  have : 0 ≤ jcTransition e 0 0 := he.trans hde
  calc
    a * b * e * c * d ≤
      jcTransition a 0 0 * jcTransition b 0 0 * jcTransition e 0 0 *
        jcTransition c 0 0 * jcTransition d 0 0 := by
      gcongr
    _ ≤ ∑ y : DNA, jcTransition a 0 0 * jcTransition b 0 0 * jcTransition e 0 y *
        jcTransition c y 0 * jcTransition d y 0 :=
      Finset.single_le_sum (fun y _ => hn 0 y) (Finset.mem_univ 0)
    _ ≤ agreement a b c d e := by
      unfold agreement
      exact Finset.single_le_sum
        (fun x _ => Finset.sum_nonneg (fun y _ => hn x y)) (Finset.mem_univ 0)

theorem agreement_shift_polynomial (a b c d e r : ℝ) :
    agreement (r * a) (r * b) (r * c) (r * d) e =
      (1 + quadraticCoefficient a b c d e * r ^ 2 +
        cubicCoefficient a b c d e * r ^ 3 +
        quarticCoefficient a b c d e * r ^ 4) / 64 := by
  rw [agreement_polynomial]
  unfold agreementPolynomial quadraticCoefficient cubicCoefficient quarticCoefficient
  ring

/-- Lemma 2.2: extending all four pendant edges strictly reduces agreement. -/
theorem agreement_shift_lt {a b c d e r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) :
    agreement (r * a) (r * b) (r * c) (r * d) e < agreement a b c d e := by
  have h₂ : 0 < quadraticCoefficient a b c d e := by
    unfold quadraticCoefficient; positivity
  have h₃ : 0 ≤ cubicCoefficient a b c d e := by
    unfold cubicCoefficient; positivity
  have h₄ : 0 ≤ quarticCoefficient a b c d e := by
    unfold quarticCoefficient; positivity
  have h₂' := mul_lt_mul_of_pos_left (pow_lt_one₀ hr.le hr1 (by norm_num : 2 ≠ 0)) h₂
  have h₃' := mul_le_mul_of_nonneg_left
    (pow_lt_one₀ hr.le hr1 (by norm_num : 3 ≠ 0)).le h₃
  have h₄' := mul_le_mul_of_nonneg_left
    (pow_lt_one₀ hr.le hr1 (by norm_num : 4 ≠ 0)).le h₄
  rw [agreement_shift_polynomial, agreement_polynomial]
  unfold agreementPolynomial
  nlinarith

/-- Every specified alignment with all columns constant has strictly smaller
conditional likelihood after a positive pendant extension. -/
theorem constant_alignment_shift_lt {a b c d e r : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hr : 0 < r) (hr1 : r < 1) (hk : k ≠ 0) :
    constantAlignment (r * a) (r * b) (r * c) (r * d) e k <
      constantAlignment a b c d e k := by
  apply pow_lt_pow_left₀
  · exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).2
      (agreement_shift_lt ha hb hc hd he hr hr1)
  · exact (div_pos (agreement_positive (mul_pos hr ha) (mul_pos hr hb)
      (mul_pos hr hc) (mul_pos hr hd) he) (by norm_num)).le
  · exact hk

theorem fidelity_shift (ν Δ t : ℝ) :
    Real.exp (-ν * (t + Δ)) = Real.exp (-ν * Δ) * Real.exp (-ν * t) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem fidelity_strict_range {ν Δ : ℝ} (hν : 0 < ν) (hΔ : 0 < Δ) :
    0 < Real.exp (-ν * Δ) ∧ Real.exp (-ν * Δ) < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  nlinarith [mul_pos hν hΔ]

/-- The retention bound for actual nonnegative gene-edge lengths. -/
theorem physical_agreement_retention {ν a b c d e : ℝ}
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Real.exp (-ν * (a + b + c + d + e)) ≤
      agreement (Real.exp (-ν * a)) (Real.exp (-ν * b))
        (Real.exp (-ν * c)) (Real.exp (-ν * d)) (Real.exp (-ν * e)) := by
  have hle (x : ℝ) (hx : 0 ≤ x) : Real.exp (-ν * x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hν hx])
  have h := agreement_retention_bound
    (Real.exp_pos (-ν * a)).le (Real.exp_pos (-ν * b)).le
    (Real.exp_pos (-ν * c)).le (Real.exp_pos (-ν * d)).le (Real.exp_pos (-ν * e)).le
    (hle a ha) (hle b hb) (hle c hc) (hle d hd) (hle e he)
  have hexp : Real.exp (-ν * a) * Real.exp (-ν * b) * Real.exp (-ν * e) *
      Real.exp (-ν * c) * Real.exp (-ν * d) = Real.exp (-ν * (a+b+c+d+e)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rwa [hexp] at h

end
end PointwiseML
