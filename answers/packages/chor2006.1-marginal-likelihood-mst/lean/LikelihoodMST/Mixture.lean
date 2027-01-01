module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Conditional log loss with simultaneous majorants. Paper `lem:mixture`. -/
theorem log_mixture {A : Type} [Fintype A] (p f : A → ℝ) (hp : Law p)
    (hf : ∀ b, 0 ≤ f b) (h : 0 < ∑ b, p b * f b) :
    ∃ (q : A → ℝ) (c : ℝ), Law q ∧ (∀ b, 0 < q b → 0 < f b) ∧
      0 ≤ c ∧ -Real.log (∑ b, p b * f b) = c + ∑ b, q b * -Real.log (f b) ∧
      ∀ g : A → ℝ, (∀ b, 0 ≤ g b) → (∀ b, 0 < f b → 0 < g b) →
        0 < (∑ b, p b * g b) ∧
        -Real.log (∑ b, p b * g b) ≤ c + ∑ b, q b * -Real.log (g b) := by
  let F := ∑ b, p b * f b
  let q := fun b => p b * f b / F
  let c := -Real.log F + ∑ b, q b * Real.log (f b)
  have hq : Law q := by
    refine ⟨fun b => div_nonneg (mul_nonneg (hp.1 b) (hf b)) h.le, ?_⟩
    simp only [q, ← Finset.sum_div]
    exact div_self h.ne'
  have hqf : ∀ b, 0 < q b → 0 < f b := by
    intro b hb
    refine (hf b).lt_of_ne fun he => ?_
    simp [q, ← he] at hb
  have bound (g : A → ℝ) (hg : ∀ b, 0 ≤ g b) (hfg : ∀ b, 0 < f b → 0 < g b) :
      0 < (∑ b, p b * g b) ∧
      -Real.log (∑ b, p b * g b) ≤ c + ∑ b, q b * -Real.log (g b) := by
    let G := ∑ b, p b * g b
    have hG : 0 < G := by
      obtain ⟨b, hb, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      have hpf := (mul_nonneg (hp.1 b) (hf b)).lt_of_ne hn.symm
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i) (hg i))
        ⟨b, hb, mul_pos (pos_of_mul_pos_left hpf (hf b))
          (hfg b (pos_of_mul_pos_right hpf (hp.1 b)))⟩
    refine ⟨hG, ?_⟩
    have hF : 0 < F := h
    have avg : (∑ b, q b * (Real.log (g b) + Real.log F -
        (Real.log (f b) + Real.log G))) ≤ ∑ b, (p b * g b / G - q b) := by
      apply Finset.sum_le_sum
      intro b _
      rcases (hq.1 b).eq_or_lt with he | hb
      · rw [← he, zero_mul, sub_zero]
        exact div_nonneg (mul_nonneg (hp.1 b) (hg b)) hG.le
      have hfb := hqf b hb
      have hgb := hfg b hfb
      rw [← Real.log_mul hgb.ne' hF.ne', ← Real.log_mul hfb.ne' hG.ne',
        ← Real.log_div (mul_pos hgb hF).ne' (mul_pos hfb hG).ne']
      refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (div_pos (mul_pos hgb hF) (mul_pos hfb hG))) hb.le).trans_eq ?_
      rw [mul_sub, mul_one]
      dsimp [q]
      field_simp
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, hq.2, one_mul] at avg
    rw [div_self hG.ne'] at avg
    simp only [c, mul_neg, Finset.sum_neg_distrib]
    linarith only [avg]
  refine ⟨q, c, hq, hqf, ?_, ?_, bound⟩
  · simpa [hp.2] using (bound (fun _ => 1) (fun _ => zero_le_one)
      (fun _ _ => zero_lt_one)).2
  · simp only [c, F, mul_neg, Finset.sum_neg_distrib, add_neg_cancel_right]

end LikelihoodMST
