module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem factor_error (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ := by
  simpa only [← mul_sub, ← sub_mul, norm_mul] using
    norm_sub_le_norm_sub_add_norm_sub (a * b) (a * d) (c * d)

theorem replace_factors {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (hc : 0 < c) (hA : 0 < A) (hQ : controlled L a Q c A)
    (xs : Level (d+1)) (w : Vec d) (hw : inDomain a w) :
    ‖(xs.map (fun i => phi L a (Q i) w)).prod -
      (Real.exp (-listRate L a Q xs w) : ℂ)‖ ≤
      xs.length * A * ‖w‖^3 * Real.exp (c * ‖w‖^2) *
        Real.exp (-((xs.length:ℝ) * c * ‖w‖^2)) := by
  have hrate (ys : Level (d+1)) :
      (ys.length:ℝ) * c * ‖w‖^2 ≤ listRate L a Q ys w := by
    induction ys with
    | nil => simp [listRate]
    | cons i ys ih =>
      simp only [listRate, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
      linarith only [ih, (hQ i w hw).2.1]
  induction xs with
  | nil => simp [listRate]
  | cons i xs ih =>
    obtain ⟨hp, _, _, he⟩ := hQ i w hw
    have hq : ‖(Real.exp (-listRate L a Q xs w) : ℂ)‖ ≤
        Real.exp (-((xs.length:ℝ) * c * ‖w‖^2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (hrate xs))
    have hcons : listRate L a Q (i :: xs) w =
        rateForm L a (Q i) w + listRate L a Q xs w := by simp [listRate]
    rw [List.map_cons, List.prod_cons, hcons, neg_add, Real.exp_add, Complex.ofReal_mul,
      List.length_cons, Nat.cast_succ]
    refine (factor_error _ _ _ _).trans ((add_le_add
      (mul_le_mul hp ih (norm_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul he hq (norm_nonneg _) (by positivity))).trans ?_)
    rw [show -(((xs.length:ℝ) + 1) * c * ‖w‖^2) =
      -(c * ‖w‖^2) + -((xs.length:ℝ) * c * ‖w‖^2) by ring, Real.exp_add,
      Real.exp_neg (c * ‖w‖^2)]
    apply le_of_eq
    have hpos : 0 < Real.exp (c * ‖w‖^2) :=
      zero_lt_one.trans_le (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (sq_nonneg _)))
    field_simp [hpos.ne']

end CriticalCensus
