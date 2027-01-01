module

public import CriticalCensus.Angles
public import CriticalCensus.WaveBounds

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

private theorem cavg_ofReal {α : Type} (P : FinLaw α) (f : α → ℝ) :
    P.cavg (fun x => (f x : ℂ)) = (P.avg f : ℂ) := by
  simp only [FinLaw.cavg, FinLaw.avg, Complex.ofReal_sum, Complex.ofReal_mul]

theorem phi_taylor {d : ℕ} (L : Frame d) (s : ℝ) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t,
      ‖phi L s P t - (1 - (rateForm L s P t : ℂ))‖ ≤ A * ‖t‖^3 := by
  obtain ⟨A, hA, hbound⟩ := angle_bound L s P
  refine ⟨4 * A^3, by positivity, fun t => ?_⟩
  let a := fun y => 2 * Real.pi * angle L s P t y
  let f := fun y => 1 + Complex.I * (a y : ℂ) - ((a y ^ 2 / 2 : ℝ) : ℂ)
  have hm : P.avg a = 0 := by
    unfold a
    rw [P.avg_mul, angle_mean, mul_zero]
  have hf : P.cavg f = 1 - (rateForm L s P t : ℂ) := by
    unfold f
    rw [P.cavg_sub, P.cavg_add, P.cavg_const, P.cavg_mul, cavg_ofReal, cavg_ofReal,
      hm, Complex.ofReal_zero, mul_zero, add_zero]
    rfl
  rw [← hf, phi, ← P.cavg_sub]
  refine (P.norm_cavg _).trans ?_
  rw [← P.avg_const (4 * A^3 * ‖t‖^3)]
  apply P.avg_mono
  intro y hy
  dsimp only [f]
  rw [mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  refine (wave_taylor _).trans ?_
  rw [mul_assoc 4 (A^3), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hbound t y hy) 3)
    (by norm_num)

private theorem exp_error {q : ℝ} (hq : 0 ≤ q) :
    ‖(1 - (q : ℂ)) - (Real.exp (-q) : ℂ)‖ ≤ q^2 := by
  have hl : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
  have hu : Real.exp (-q) ≤ 1 - q + q^2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos q)]
    have hn : 0 ≤ 1 - q + q^2 := by nlinarith only [sq_nonneg (q - 1), hq]
    calc
      1 ≤ (1 - q + q^2) * (q + 1) := by linarith only [pow_nonneg hq 3]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp q) hn
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [hu]

theorem phi_comparison {d : ℕ} (L : Frame d) {s : ℝ} (hs : 0 < s) (P : Block d) :
    ∃ A : ℝ, 0 < A ∧ ∀ t, inDomain s t →
      ‖phi L s P t - (Real.exp (-rateForm L s P t) : ℂ)‖ ≤ A * ‖t‖^3 := by
  obtain ⟨A, hA, htaylor⟩ := phi_taylor L s P
  obtain ⟨B, hB, hrate⟩ := rate_bounds L s P
  refine ⟨A + B^2 * s, by positivity, fun t ht => ?_⟩
  have ht' : ‖t‖ ≤ s := by
    have h : ‖s⁻¹ • t‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      exact (abs_le.mpr ⟨(ht i).1, (ht i).2.le⟩).trans (by norm_num)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs,
      mul_one] at h
  obtain ⟨hq, hq'⟩ := hrate t
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (htaylor t) ?_)
  calc
    _ ≤ (rateForm L s P t)^2 := exp_error hq
    _ ≤ (B * ‖t‖^2)^2 := pow_le_pow_left₀ hq hq' 2
    _ = B^2 * ‖t‖ * ‖t‖^3 := by ring
    _ ≤ _ := by gcongr

end CriticalCensus
