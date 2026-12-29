module

public import CappedRF.Cube

@[expose] public noncomputable section

namespace CappedRF

open scoped Classical BigOperators

private theorem dot_neg {d : ℕ} (a x : Assignment d) :
    dot (fun j => !(a j)) x = - dot a x := by
  rw [dot, dot, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases a j <;> cases x j <;> simp [sign]

theorem pairedScore {m d : ℕ} (A : Fin m → Assignment d) (x : Assignment d) :
    pairLoss A (cube x) = 2 * (m : ℤ) * d - ∑ i, |dot (A i) x| := by
  unfold pairLoss
  simp only [cornerDistance, dot_neg]
  have hrow (t : ℤ) :
      min (d : ℤ) (d - t) + min (d : ℤ) (d - -t) = 2 * (d : ℤ) - |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, min_eq_right (by omega), min_eq_left (by omega)]
      omega
    · rw [abs_of_nonpos h, min_eq_left (by omega), min_eq_right (by omega)]
      omega
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem bilinearThreshold {m d : ℕ} (A : Fin m → Assignment d) (x : Assignment d) (h : ℤ) :
    h ≤ ∑ i, |dot (A i) x| ↔ ∃ u : Assignment m, h ≤ bilinear A u x := by
  constructor
  · intro ht
    let u : Assignment m := fun i => decide (0 ≤ dot (A i) x)
    refine ⟨u, le_trans ht (le_of_eq ?_)⟩
    unfold bilinear
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : 0 ≤ dot (A i) x
    · simp [u, sign, hh, abs_of_nonneg hh]
    · simp [u, sign, hh, abs_of_nonpos (le_of_not_ge hh)]
  · rintro ⟨u, hu⟩
    refine le_trans hu (Finset.sum_le_sum ?_)
    intro i _
    cases hc : u i
    · simpa [hc, sign] using neg_le_abs (dot (A i) x)
    · simpa [hc, sign] using le_abs_self (dot (A i) x)

theorem cubeThreshold {m d : ℕ} (A : Fin m → Assignment d) (h : ℤ) :
    (∃ x : Assignment d, pairLoss A (cube x) ≤ 2 * (m : ℤ) * d - h) ↔
      ∃ (u : Assignment m) (x : Assignment d), h ≤ bilinear A u x := by
  constructor
  · rintro ⟨x, hx⟩
    rw [pairedScore] at hx
    obtain ⟨u, hu⟩ := (bilinearThreshold A x h).mp (by omega)
    exact ⟨u, x, hu⟩
  · rintro ⟨u, x, hu⟩
    have hsum := (bilinearThreshold A x h).mpr ⟨u, hu⟩
    exact ⟨x, (pairedScore A x).trans_le (by omega)⟩

end CappedRF
