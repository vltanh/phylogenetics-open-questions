module

public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

/-- **Lemma 6** (`lem:ratios`). Log-ratio estimate for a constant relative pattern. -/
theorem constant_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} (hf : isolated f x 0) (hg : g 0 = x)
    {a b : E → ℝ} (ha : legal a) (hb : legal b) (hA : total a ≤ q.H)
    (hB : total b ≤ q.H) (h : total b ≤ total a + 8*q.s) :
    Real.exp (-18*q.s) * site f a x ≤ site g b x := by
  have hu : site f a x ≤ 1 - total a + 2 * total a ^ 2 := by
    rw [← hf.1]
    exact (no_change ha (fun y hy ↦ hf.2 y (hy.trans hf.1))).2
  have hl : 1 - total b ≤ site g b x := by
    simpa [flips] using reconstruction hb hg q.spos.le (by simp [flips])
  have hA0 : 0 ≤ total a := Finset.sum_nonneg fun e _ ↦ (ha e).1
  have hhalf : 1/2 ≤ site g b x := by linarith only [hl, hB, q.small]
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc
    site f a x ≤ site g b x + 9 * q.s := by
      linarith only [hu, hl, h, pow_le_pow_left₀ hA0 hA 2, q.square]
    _ ≤ (18 * q.s + 1) * site g b x := by
      linarith only [mul_le_mul_of_nonneg_left hhalf q.spos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith only [hhalf])

/-- **Lemma 6** (`lem:ratios`). Log-ratio estimate for a retained display. -/
theorem retained_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hl : ∀ e, q.δ ≤ a e) (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    (h : preserved f g a b x) :
    Real.exp (-1/(n:ℝ)) * site f a x ≤ site g b x := by
  obtain ⟨i, j, z, z', hf, hz, hg, hz', hij⟩ := h
  have hA0 : 0 ≤ total a := Finset.sum_nonneg fun e _ ↦ (ha e).1
  have hu : site f a x ≤ a i / 3 + q.H ^ 2 :=
    (one_change ha hz hf.2).trans (add_le_add_right (pow_le_pow_left₀ hA0 hA _) _)
  have hnew : a i / 3 * (1 - q.H) ≤ site g b x := by
    have hw : ∀ e ∈ flips z', a i ≤ b e := by simpa [hz'] using hij
    have hrec := reconstruction hb hg (ha i).1 hw
    rw [hz', Finset.card_singleton, pow_one] at hrec
    exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hB _)
      (div_nonneg (ha i).1 (by norm_num))) hrec
  have hhalf : a i / 3 ≤ 2 * site g b x := by
    linarith only [hnew, mul_le_mul_of_nonneg_left q.small (ha i).1, (ha i).1]
  let c := q.H + 3 * q.H ^ 2 / q.δ
  have hd : 0 ≤ 3 * q.H ^ 2 / q.δ :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) q.dpos.le
  have hc : 0 ≤ c := add_nonneg (hA0.trans hA) hd
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (scale_bounds q).1
  have herr : 2 * c ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀' hn]
    unfold c
    linarith only [q.error]
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc
    site f a x ≤ site g b x + c * (a i / 3) := by
      have hm := mul_le_mul_of_nonneg_left (hl i) hd
      rw [div_mul_cancel₀ _ q.dpos.ne'] at hm
      unfold c
      linarith only [hu, hnew, hm]
    _ ≤ (2 * c + 1) * site g b x := by
      linarith only [mul_le_mul_of_nonneg_left hhalf hc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((add_le_add_left herr 1).trans (Real.add_one_le_exp _))
      (by linarith only [hhalf, (ha i).1])

end NNISPRGap
