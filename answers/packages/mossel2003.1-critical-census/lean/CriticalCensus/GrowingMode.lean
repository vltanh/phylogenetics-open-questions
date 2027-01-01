module

public import CriticalCensus.Rotation

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem growing_mode {q b : ℕ} {M : Channel q} (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (u v : Vec q) (i j : Fin q) (r c K : ℝ), 0 < r ∧ 1 < (b:ℝ)*r ∧ 0 < c ∧ 0 < K ∧
      ∀ n : ℕ,
      ((M^n).mulVec u i - (M^n).mulVec u j)^2 +
        ((M^n).mulVec v i - (M^n).mulVec v j)^2 = r^n * c ∧
      ∀ a, ((M^n).mulVec u a)^2 + ((M^n).mulVec v a)^2 ≤ r^n * K := by
  unfold Below at hg
  push Not at hg
  obtain ⟨z, hz, hz₁, hbr⟩ := hg
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨w, hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw.2
  change w i ≠ 0 at hi
  obtain ⟨j, hj⟩ : ∃ j, w i ≠ w j := by
    by_contra! hc
    apply hz₁
    apply mul_right_cancel₀ hi
    calc
      z * w i = ∑ j, (M i j : ℂ) * w j := congrFun hw.apply_eq_smul.symm i
      _ = ∑ j, (M i j : ℂ) * w i :=
        Finset.sum_congr rfl fun j _ => congrArg ((M i j : ℂ) * ·) (hc j).symm
      _ = 1 * w i := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, hM.2, Complex.ofReal_one]
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun a => Complex.normSq (w a)) ⟨i, Finset.mem_univ i⟩
  let u : Vec q := fun a => (w a).re
  let v : Vec q := fun a => (w a).im
  have hr := pos_of_mul_pos_right (zero_lt_one.trans hbr) (Nat.cast_nonneg _)
  refine ⟨u, v, i, j, ‖z‖^2, Complex.normSq (w i - w j), Complex.normSq (w k), hr,
    hbr, Complex.normSq_pos.mpr (sub_ne_zero.mpr hj),
    (Complex.normSq_pos.mpr hi).trans_le (hk i (Finset.mem_univ i)), ?_⟩
  intro n
  obtain ⟨hu, hv⟩ := power_parts hw n
  have hre (a) : (M^n).mulVec u a = (z^n * w a).re := by
    rw [Complex.mul_re]
    exact congrFun hu a
  have him (a) : (M^n).mulVec v a = (z^n * w a).im := by
    rw [Complex.mul_im]
    exact congrFun hv a
  have hs (x : ℂ) : x.re^2 + x.im^2 = Complex.normSq x := by rw [Complex.normSq_apply, sq, sq]
  have hpow : Complex.normSq (z^n) = (‖z‖^2)^n := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, pow_right_comm]
  constructor
  · simp only [hre, him, ← Complex.sub_re, ← Complex.sub_im, ← mul_sub, hs,
      Complex.normSq_mul, hpow]
  · intro a
    rw [hre, him, hs, Complex.normSq_mul, hpow]
    exact mul_le_mul_of_nonneg_left (hk a (Finset.mem_univ a)) (pow_nonneg hr.le _)

end CriticalCensus
