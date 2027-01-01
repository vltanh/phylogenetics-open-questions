module

public import NNISPRGap.Model
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

private theorem varied_tally_le {X R : Type} [Fintype R] {N : ℕ}
    (D : Classes X R) (d : Fin N → X) :
    tally (fun x ↦ x ≠ D.o) d ≤ (∑ i, tally (D.A i) d) + tally (other D) d := by
  unfold tally
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hpos (i : R) (_ : i ∈ Finset.univ) :
      0 ≤ if D.A i (d j) then (1 : ℝ) else 0 := ite_nonneg zero_le_one le_rfl
  have ho : 0 ≤ if other D (d j) then (1 : ℝ) else 0 := ite_nonneg zero_le_one le_rfl
  by_cases hx : d j ≠ D.o
  · rw [ite_eq_left hx]
    by_cases h : ∃ i, D.A i (d j)
    · obtain ⟨i, hi⟩ := h
      have hm := Finset.single_le_sum hpos (Finset.mem_univ i)
      rw [ite_eq_left hi] at hm
      exact hm.trans (le_add_of_nonneg_right ho)
    · push Not at h
      rw [ite_eq_left (show other D (d j) from ⟨hx, h⟩)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg hpos)
  · rw [ite_eq_right hx]
    exact add_nonneg (Finset.sum_nonneg hpos) ho

/-- **Equation 3** (`eq:counts`). Total number of nonconstant reports on the frequency event. -/
theorem varied_count {X R : Type} [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d) :
    tally (fun x => x ≠ D.o) d ≤ 4*(n:ℝ)*N*q.s := by
  have hNs : 0 ≤ (N : ℝ) * q.s := mul_nonneg (Nat.cast_nonneg _) q.spos.le
  have hclass (i : R) : tally (D.A i) d ≤ 8/5 * (N * q.s) := by
    linarith only [(abs_le.mp (hd.1 i)).2,
      mul_le_mul_of_nonneg_left (D.range i).2 hNs, hNs]
  have hsum : (∑ i, tally (D.A i) d) ≤ 2 * (n : ℝ) * (8/5 * (N * q.s)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ hclass i) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (mul_nonneg (by norm_num) hNs)
  have hn := (scale_bounds q).1
  have hother : tally (other D) d ≤ N * q.s / 10000 :=
    hd.2.trans (div_le_div_of_nonneg_left hNs (by norm_num) (by linarith only [hn]))
  refine (varied_tally_le D d).trans ?_
  linarith only [hsum, hother, le_mul_of_one_le_left hNs hn, hNs]

end NNISPRGap
