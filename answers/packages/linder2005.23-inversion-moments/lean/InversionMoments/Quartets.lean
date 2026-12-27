module

public import InversionMoments.Perturbation

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


theorem quartet_recovery (a b c d t ab ac ad bc bd cd err : ℝ) (ht : 2*err < t)
    (hab : |ab-(a+b)| ≤ err) (hac : |ac-(a+c+t)| ≤ err)
    (had : |ad-(a+d+t)| ≤ err) (hbc : |bc-(b+c+t)| ≤ err)
    (hbd : |bd-(b+d+t)| ≤ err) (hcd : |cd-(c+d)| ≤ err) :
    ab + cd < ac + bd ∧ ab + cd < ad + bc ∧
      |((ac+bd)-(ab+cd))/2 - t| ≤ 2*err ∧
      |((ab+ac)-bc)/2 - a| ≤ 3*err/2 := by
  rw [abs_le] at hab hac had hbc hbd hcd
  refine ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem exposure_edge_error (a b c d t ab ac bd cd err : ℝ)
    (hab : |ab-(a+b)| ≤ err) (hac : |ac-(a+c+t)| ≤ err)
    (hbd : |bd-(b+d+t)| ≤ err) (hcd : |cd-(c+d)| ≤ err) :
    |((ac+bd)-(ab+cd))/2 - t| ≤ 2*err := by
  rw [abs_le] at hab hac hbd hcd
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem realized_distance_error (eta estimate n count err countErr : ℝ)
    (h : |estimate-eta| ≤ err) (q : |count/n-eta| ≤ countErr) :
    |estimate-count/n| ≤ err + countErr := by
  rw [abs_le] at h q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end InversionMoments
