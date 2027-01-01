module

public import NNISPRGap.Frequencies
public import NNISPRGap.Boxes

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 5** (`lem:fit`). Profile lower bound from the constant trial fit. -/
theorem trial_peak {E X R : Type} [Fintype E] [Fintype R] {n N : ℕ} {D : Classes X R}
    (q : Scale n) (hr : Fintype.card R ≤ 2*n) (hm : Fintype.card E ≤ 2*n)
    {d : Fin N → X} (hd : good D q d) {f : Report E X} (hf : regular n D f) :
    Real.exp (-128 * (n:ℝ)^2 * gap q N) ≤ peak f d := by
  obtain ⟨hn, hL, _, _, hs, _⟩ := scale_bounds q
  let a : E → ℝ := fun _ => q.s
  have ha : legal a := fun _ => ⟨q.spos.le, hs.trans (by norm_num)⟩
  have hns := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) q.spos.le
  have hsum : total a ≤ q.H := by
    have hm' : (Fintype.card E:ℝ) ≤ 2 * (n:ℝ) := by exact_mod_cast hm
    have ht : total a ≤ 2 * (n:ℝ) * q.s := by
      simpa [total, a] using mul_le_mul_of_nonneg_right hm' q.spos.le
    linarith only [ht, hns, q.th, mul_le_mul_of_nonneg_left q.st (Nat.cast_nonneg (α := ℝ) n)]
  let loss (j : Fin N) :=
    -4 * (n:ℝ) * q.s + (-3 * (n:ℝ) * q.L) * (if d j ≠ D.o then (1:ℝ) else 0)
  have hsite (j : Fin N) : Real.exp (loss j) ≤ site f a (d j) := by
    by_cases hj : d j = D.o
    · simpa [loss, hj, hf.2.2.1, a] using trial_site q hm f
    · refine le_trans ?_ (universal_site q hf.2.1 (d j) ha (fun _ => q.ds) hsum)
      rw [Real.exp_le_exp]
      simp only [loss, ite_eq_left hj, mul_one]
      linarith only [hns]
  have hloss : -128 * (n:ℝ)^2 * gap q N ≤ ∑ j, loss j := by
    have hnL : 1 ≤ (n:ℝ) * q.L :=
      one_le_mul_of_one_le_of_one_le hn (by linarith only [q.large])
    have base := mul_le_mul_of_nonneg_left hnL (mul_nonneg hns (Nat.cast_nonneg (α := ℝ) N))
    have count := mul_le_mul_of_nonneg_left (varied_count q hr hd)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hL.le)
    have htotal : (∑ j, loss j) =
        N * (-4 * (n:ℝ) * q.s) + (-3 * (n:ℝ) * q.L) * tally (fun x => x ≠ D.o) d := by
      simp only [loss, tally, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      congr!
    rw [htotal, gap]
    linarith only [base, count]
  calc
    _ ≤ Real.exp (∑ j, loss j) := Real.exp_le_exp.mpr hloss
    _ = ∏ j, Real.exp (loss j) := Real.exp_sum _ _
    _ ≤ likelihood f d a :=
      Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun j _ => hsite j)
    _ ≤ peak f d := (profile_max f d).2 a ha

end NNISPRGap
