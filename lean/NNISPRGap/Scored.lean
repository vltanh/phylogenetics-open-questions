module

public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 6** (`lem:ratios`). Log-ratio estimate for an active character. -/
theorem scored_site {E X : Type} [Fintype E] {n : ℕ} (q : Scale n)
    {f g : Report E X} {x : X} {a b : E → ℝ} (ha : legal a) (hb : legal b)
    (hA : total a ≤ q.H) (hB : total b ≤ q.H)
    {k l : ℕ} (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2)
    (h : cutRealization f g q.s b x k l) :
    Real.exp (((k:ℝ)-l-1/1000)*q.L) * site f a x ≤ site g b x := by
  obtain ⟨hold,z,hz,hc,hw⟩ := h
  have hA0 : 0 ≤ total a := Finset.sum_nonneg (fun e _ => (ha e).1)
  have hupper : site f a x ≤ Real.exp ((k:ℝ)*(-q.L+q.L/10000)) := by
    rw [Real.exp_natCast_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (hA0.trans hA) q.upper _)
    rcases hk with rfl | rfl
    · rw [pow_one]
      have hne : f 0 ≠ x := by
        intro he
        have he' := hold 0 he
        simp [flips] at he'
      exact (varied_site ha hne).trans hA
    · exact (absent_site ha hold).trans (pow_le_pow_left₀ hA0 hA _)
  have hlower := reconstruction hb hz q.spos.le hw
  rw [hc] at hlower
  have hen : Real.exp ((l:ℝ)*(-q.L-q.L/10000)-1) ≤ site g b x := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul]
    refine le_trans ?_ hlower
    exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le q.lower _)
      ((scale_bounds q).2.2.2.2.2.trans (by linarith))
      (Real.exp_pos _).le (by have := q.spos; positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  apply le_trans _ hen
  rw [Real.exp_le_exp]
  rcases hk with rfl|rfl <;> rcases hl with rfl|rfl <;> norm_num <;> linarith [q.large]


end NNISPRGap
