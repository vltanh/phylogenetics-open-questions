module

public import NNISPRGap.Deviation
public import NNISPRGap.Population

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem abundant_tail {n N : ℕ} (q : Scale n) (hN : abundant q N) :
    (4 * (n:ℝ) + 1) * singleTail q N ≤ failureBound q N := by
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (scale_bounds q).1
  have hscale : 4 * (n:ℝ) ≤ N*q.s/(20000000000*n) := by
    rw [le_div_iff₀ (by positivity)]
    unfold abundant at hN
    linarith only [hN, sq_nonneg (n:ℝ)]
  have hcoef := (Real.add_one_le_exp (4 * (n:ℝ))).trans (Real.exp_le_exp.mpr hscale)
  unfold singleTail failureBound
  refine (mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- **Lemma 4** (`lem:counts`). Concentration of the split frequencies from the one-site probability estimates. -/
theorem good_sample {X R : Type} [Fintype X] [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hN : abundant q N)
    {p : Distribution X} (hp : centered D q p) :
    chance (iid p N) (fun d => ¬ good D q d) ≤ failureBound q N := by
  let A (i : R) (d : Fin N → X) := (N:ℝ)*q.s/10000 < |tally (D.A i) d - N*q.s*D.w i|
  let B (d : Fin N → X) := (N:ℝ)*q.s/(10000*n) < tally (other D) d
  have hbad (d : Fin N → X) (hd : ¬ good D q d) : (∃ i, A i d) ∨ B d := by
    refine or_iff_not_imp_left.mpr fun h => ?_
    exact lt_of_not_ge fun hb => hd ⟨fun i => le_of_not_gt fun hi => h ⟨i, hi⟩, hb⟩
  have hpmf := iid_pmf hp.1 N
  calc
    _ ≤ chance (iid p N) (fun d => (∃ i, A i d) ∨ B d) := chance_mono hpmf hbad
    _ ≤ chance (iid p N) (fun d => ∃ i, A i d) + chance (iid p N) B :=
      chance_or hpmf _ B
    _ ≤ (∑ _ : R, 2 * singleTail q N) + singleTail q N :=
      add_le_add ((chance_exists hpmf A).trans (Finset.sum_le_sum fun i _ => split_tail q N hp i))
        (other_tail q N hp)
    _ ≤ (4 * (n:ℝ) + 1) * singleTail q N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hr' : (Fintype.card R:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hr
      have ht : 0 ≤ singleTail q N := Real.exp_nonneg _
      linarith only [mul_le_mul_of_nonneg_right hr' ht]
    _ ≤ failureBound q N := abundant_tail q hN

end NNISPRGap
