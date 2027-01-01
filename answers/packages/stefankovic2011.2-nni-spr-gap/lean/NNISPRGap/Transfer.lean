module

public import NNISPRGap.Model
public import NNISPRGap.Stable
public import NNISPRGap.Scored
public import NNISPRGap.Regraft

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

open scoped Classical

/-- **Lemma 6** (`lem:ratios`). Patternwise lower bound from cut, retained-edge or projection conditions. -/
theorem charge_site {E X R : Type} [Fintype E] [Fintype X] {D : Classes X R}
    {n : ℕ} (q : Scale n) (hm : Fintype.card E ≤ 2*n)
    {f g : Report E X} (hf : regular n D f) (hg : regular n D g)
    {C : Plan D} {a b : E → ℝ} (ha : shortFit q a) (hb : realizes C q f g a b) (x : X) :
    Real.exp (charge C q x) * site f a x ≤ site g b x := by
  obtain ⟨ha, hlow, hA⟩ := ha
  obtain ⟨⟨hb, hlow', hB⟩, hAB, hon, hoff⟩ := hb
  by_cases hx : x = D.o
  · subst x
    have hcharge : charge C q D.o = -18 * q.s := by simp [charge, other, D.excl]
    rw [hcharge]
    exact constant_site q hf.2.2 hg.2.2.1 ha hb hA hB hAB
  have hp := site_law ha f
  have weaken {t : ℝ} (ht : charge C q x ≤ t)
      (h : Real.exp t * site f a x ≤ site g b x) :
      Real.exp (charge C q x) * site f a x ≤ site g b x :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (hp.1 x)).trans h
  have hn : 0 ≤ 1 / (n:ℝ) := by positivity
  by_cases ho : other D x
  · refine weaken (t := -3 * (n:ℝ) * q.L) ?_ ?_
    · simp only [charge, ite_eq_left hx, ite_eq_left ho, ho.2, ite_false,
        mul_one, zero_mul, sum_const_zero, add_zero]
      linarith only [q.spos, hn]
    · have h1 : site f a x ≤ 1 :=
        (single_le_sum (fun y _ => hp.1 y) (mem_univ x)).trans_eq hp.2
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) h1).trans
        (universal_site q hg.2.1 x hb hlow' hB)
  obtain ⟨i, hi⟩ : ∃ i, D.A i x := by
    by_contra! h
    exact ho ⟨hx, h⟩
  have hclass (j : R) : D.A j x ↔ j = i := by
    exact ⟨fun hj => D.disj x j i hj hi, fun h => h.symm ▸ hi⟩
  have hcharge : charge C q x = -18 * q.s - 1 / (n:ℝ) +
      (if i ∈ C.active then credit C i * q.L else 0) := by
    simp only [charge, ite_eq_left hx, ite_eq_right ho, mul_zero, sub_zero, hclass,
      ite_mul, one_mul, zero_mul, sum_ite_eq']
  by_cases hi' : i ∈ C.active
  · refine weaken (t := credit C i * q.L) ?_ ?_
    · rw [hcharge, ite_eq_left hi']
      linarith only [q.spos, hn]
    · exact scored_site q ha hb hA hB (C.before i hi') (C.after i hi') (hon i hi' x hi)
  · refine weaken (t := -1 / (n:ℝ)) ?_ ?_
    · rw [hcharge, ite_eq_right hi', neg_div]
      linarith only [q.spos]
    · rcases hoff i hi' x hi with h | h
      · exact retained_site q ha hb hlow hA hB h
      · exact projection_site q hm ha hb hB h

end NNISPRGap
