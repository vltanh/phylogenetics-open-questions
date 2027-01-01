module

public import NNISPRGap.Specification

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

private theorem intensity_sum {D : Classes Observed Split} (S : Component Branch D) (i : Split) :
    intensity S i = ∑ e, if S.label e = i then S.coeff e else 0 := by
  by_cases h : ∃ e, S.label e = i
  · rw [intensity, dite_eq_left h, Fintype.sum_eq_single h.choose, ite_eq_left h.choose_spec]
    intro e he
    exact ite_eq_right fun hi => he (S.distinct (hi.trans h.choose_spec.symm))
  · rw [intensity, dite_eq_right h]
    exact (Finset.sum_eq_zero fun e _ => ite_eq_right fun he => h ⟨e, he⟩).symm

theorem five_weights {D : Classes Observed Split} {S U : Component Branch D}
    (hD : fiveClasses D) (hs : specified S 9 leftLabels leftLengths)
    (hu : specified U 7 rightLabels rightLengths) (i : Split) :
    D.w i = (intensity S i + intensity U i)/2 := by
  rw [hD.2.2, intensity_sum, intensity_sum, hs.2.1, hs.2.2, hu.2.1, hu.2.2]
  fin_cases i <;> norm_num [Branch, Fin.sum_univ_succ, leftLabels, leftLengths, rightLabels,
    rightLengths, halfUnits]

end NNISPRGap
