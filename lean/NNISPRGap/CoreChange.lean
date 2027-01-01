module

public import NNISPRGap.Reconstruct
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem weighted_cuts {D : Classes Observed Split} (hD : fiveClasses D) (x : Row) :
    ∑ i : Split, (cut5 x i : ℝ) * D.w i = (10 + (coreScore (shape x) : ℝ))/2 := by
  simp only [hD.2.2, ← mul_div_assoc, ← Finset.sum_div]
  congr 1
  exact_mod_cast score_cut x

/-- **Proposition 9** (`prop:moves`). Fit and pattern witnesses for every strict comparison on the five-leaf core. -/
theorem edit_five {D : Classes Observed Split} (hD : fiveClasses D)
    {x y : Row} (h : coreScore (shape y) < coreScore (shape x)) (q : Scale 5) :
    edit D q (report5 x) (report5 y) := by
  have hgain : 1/2 ≤ ∑ i : Split, ((cut5 x i : ℝ) - cut5 y i) * D.w i := by
    simp only [sub_mul, Finset.sum_sub_distrib, weighted_cuts hD]
    have hstep : (coreScore (shape y) : ℝ) + 1 ≤ coreScore (shape x) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith only [hstep]
  let C : Plan D := {
    active := Finset.univ
    k := cut5 x
    l := cut5 y
    size := by decide
    before := fun i _ => cut_values x i
    after := fun i _ => cut_values y i
    gain := hgain }
  have htotal : total (fun _ : Branch => q.s) = 7*q.s := by simp [total, Branch]
  refine ⟨C, fun a ha _ => ⟨fun _ => q.s, ?_, ?_, ?_, ?_⟩⟩
  · have hs : q.s ≤ 3/4 := (scale_bounds q).2.2.2.2.1.trans (by norm_num)
    refine ⟨fun _ => ⟨q.spos.le, hs⟩, fun _ => q.ds, ?_⟩
    have hth := q.th
    norm_num at hth
    linarith only [htotal, q.st, hth, q.spos]
  · have ha0 : 0 ≤ total a := Finset.sum_nonneg fun e _ => (ha.1 e).1
    linarith only [htotal, ha0, q.spos]
  · intro i _ u hu
    rw [hD.2.1] at hu
    exact exact_cuts x y i hu q.s
  · intro i hi
    exact (hi (Finset.mem_univ i)).elim

end NNISPRGap
