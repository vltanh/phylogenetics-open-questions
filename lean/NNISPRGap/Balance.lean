module

public import NNISPRGap.Model
public import NNISPRGap.Frequencies

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem score_sum {X R : Type} {D : Classes X R} {n N : ℕ}
    (q : Scale n) {d : Fin N → X} (hd : good D q d) (C : Plan D) :
    48/100*((N:ℝ)*q.s) ≤ ∑ i ∈ C.active, tally (D.A i) d * credit C i := by
  have hNs := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) q.spos.le
  have hclass (i : R) (hi : i ∈ C.active) :
      N*q.s * (((C.k i:ℝ)-C.l i)*D.w i - 1/500) ≤ tally (D.A i) d * credit C i := by
    have hcoef : |(C.k i:ℝ) - C.l i| ≤ 1 := by
      rcases C.before i hi with hk | hk <;> rcases C.after i hi with hl | hl <;>
        norm_num [hk, hl]
    have herr : |((C.k i:ℝ) - C.l i) * (tally (D.A i) d - N*q.s*D.w i)| ≤ N*q.s/10000 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hcoef).trans (hd.1 i)
    have hcount : tally (D.A i) d ≤ 8/5 * (N*q.s) := by
      linarith only [(abs_le.mp (hd.1 i)).2, mul_le_mul_of_nonneg_left (D.range i).2 hNs, hNs]
    unfold credit
    linarith only [(abs_le.mp herr).1, hcount, hNs]
  refine le_trans ?_ (Finset.sum_le_sum hclass)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_comm (48/100 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hNs
  have hsize : (C.active.card:ℝ) ≤ 10 := by exact_mod_cast C.size
  linarith only [C.gain, hsize]

private theorem charge_tallies {X R : Type} {D : Classes X R} {n N : ℕ}
    (q : Scale n) (d : Fin N → X) (C : Plan D) :
    (∑ j, charge C q (d j)) = N * (-18*q.s) - tally (fun x => x ≠ D.o) d / n -
      3*(n:ℝ)*q.L * tally (other D) d + (∑ i ∈ C.active, tally (D.A i) d * credit C i)*q.L := by
  unfold charge tally
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
  congr!

/-- **Lemma 7** (`lem:gain`). Total gain from the simultaneous count conditions. -/
theorem charge_sum {X R : Type} [Fintype R] {D : Classes X R} {n N : ℕ}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) {d : Fin N → X} (hd : good D q d)
    (C : Plan D) :
    2*gap q N + 4*(N:ℝ)*q.s ≤ ∑ j, charge C q (d j) := by
  have hn : 0 < (n:ℝ) := zero_lt_one.trans_le (scale_bounds q).1
  have hL := (scale_bounds q).2.1
  have hNs := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) q.spos.le
  have hvar : tally (fun x => x ≠ D.o) d / n ≤ 4 * (N*q.s) := by
    rw [div_le_iff₀ hn]
    linarith only [varied_count q hr hd]
  have hother := (le_div_iff₀ (by positivity : 0 < 10000 * (n:ℝ))).mp hd.2
  rw [charge_tallies, gap]
  linarith only [hvar, mul_le_mul_of_nonneg_right hother hL.le,
    mul_le_mul_of_nonneg_right (score_sum q hd C) hL.le,
    mul_le_mul_of_nonneg_left q.large hNs, hNs]

end NNISPRGap
