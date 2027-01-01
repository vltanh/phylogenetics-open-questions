module

public import NNISPRGap.Pulse
public import NNISPRGap.Distinct
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

theorem pendant_realization (x : Row) : reachable 5 (report5 x) := by
  intro y
  let z : Branch → Letter := ![0, y 0, y 1, y 2, y 3, 0, 0]
  refine ⟨z, ?_, ?_⟩
  · funext j
    simp [report5, word, Fin.sum_univ_seven, z]
    fin_cases j <;> simp [columns, twig]
  · have hsub : flips z ⊆ ({1, 2, 3, 4} : Finset Branch) := by
      intro i hi
      fin_cases i <;> simp [z, flips] at hi ⊢
    have hcard : ({1, 2, 3, 4} : Finset Branch).card = 4 := by decide
    exact (card_le_card hsub).trans (by rw [hcard]; decide)

theorem regular_five {D : Classes Observed Split} (ho : D.o = 0) (x : Row) :
    regular 5 D (report5 x) := by
  have hc := (columns_valid x).1
  rw [regular, ho]
  refine ⟨reads_word hc, pendant_realization x, report_zero x, ?_⟩
  intro z hz h
  rcases few_flips h with hzero | ⟨e, t, ht, rfl⟩
  · exact hzero
  · rw [report_pulse] at hz
    exact (pattern_nonzero (hc e) ht hz).elim

end NNISPRGap
