module

public import NNISPRGap.Columns

@[expose] public noncomputable section

namespace NNISPRGap

theorem report_zero (x : Row) : report5 x 0 = 0 := by
  funext i
  simp [report5, word]

theorem report_pulse (x : Row) (e : Branch) (t : Letter) :
    report5 x (pulse e t) = pattern (columns x e) t := by
  funext i
  unfold report5 word
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · simp [pulse, pattern]
  · intro j _ hj
    simp [pulse, hj]

theorem pulse_flips (e : Branch) {t : Letter} (h : t ≠ 0) : flips (pulse e t) = {e} := by
  ext i
  by_cases hi : i = e <;> simp [flips, pulse, hi, h]

theorem single_pulse {z : Branch → Letter} {e : Branch} (h : flips z = {e}) :
    z e ≠ 0 ∧ z = pulse e (z e) := by
  have hm (i : Branch) : z i ≠ 0 ↔ i = e := by
    rw [← Finset.mem_singleton, ← h]
    simp [flips]
  refine ⟨(hm e).mpr rfl, ?_⟩
  funext i
  by_cases hi : i = e
  · simp [pulse, hi]
  · rw [pulse, ite_eq_right hi]
    exact not_not.mp (mt (hm i).mp hi)

theorem few_flips {z : Branch → Letter} (h : (flips z).card < 2) :
    z = 0 ∨ ∃ e t, t ≠ 0 ∧ z = pulse e t := by
  by_cases hz : (flips z).card = 0
  · left
    funext e
    have he := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp hz) e
    simpa [flips] using he
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp (show (flips z).card = 1 by omega)
    exact Or.inr ⟨e, z e, single_pulse he⟩

end NNISPRGap
