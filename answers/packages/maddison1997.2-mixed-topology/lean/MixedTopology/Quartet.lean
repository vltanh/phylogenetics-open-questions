module

public import MixedTopology.QuartetDefs

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

theorem unmix (h : ℝ) (hh : h < 1) (z : ℕ → ℝ) (p u : ℝ) (t : ℕ)
    (e : forward h z p t = forward h z u t) : p = u := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [forward, forward] at e
    exact ih (mul_left_cancel₀ (sub_pos.mpr hh).ne' (add_right_cancel e))

theorem crossed_id (d q : ℝ) :
    9*crossed d q = 1 + d/4 - (amplitude d q 1 - d*(1-q)/8)*(1+q) := by
  simp only [crossed, amplitude, pow_one]
  ring

theorem crossed_strict {d e q r : ℝ} (hd : 0 ≤ d) (he : e ≤ 1) (hq : q < 1)
    (hr : 0 ≤ r) (hr' : r < 1) (a : amplitude d q 1 = amplitude e r 1)
    (h : d < e) : crossed d q < crossed e r := by
  have u : r < q := by
    by_contra! hx
    have t : (1-3*e/4)*(1-r) < (1-3*d/4)*(1-q) :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) (by linarith)
        (by linarith) (by linarith)
    simp only [amplitude, pow_one] at a
    linarith
  have w : d*(1-q) ≤ e*(1-r) :=
    mul_le_mul (le_of_lt h) (by linarith) (by linarith) (by linarith)
  have z : 0 < amplitude e r 1 - e*(1-r)/8 := by
    have t := mul_pos (by linarith : 0 < 1-7*e/8) (sub_pos.mpr hr')
    simp only [amplitude,pow_one]
    linarith
  have f : (amplitude e r 1 - e*(1-r)/8)*(1+r) ≤
      (amplitude d q 1 - d*(1-q)/8)*(1+q) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  linarith [crossed_id d q, crossed_id e r]

theorem quartet {d e q r : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hd' : d ≤ 1)
    (he' : e ≤ 1) (hq : 0 ≤ q) (hr : 0 ≤ r) (hq' : q < 1) (hr' : r < 1)
    (a : amplitude d q 1 = amplitude e r 1)
    (b : crossed d q = crossed e r) : d = e ∧ q = r := by
  rcases lt_trichotomy d e with l|l|l
  · exact (crossed_strict hd he' hq' hr hr' a l).ne b |>.elim
  · subst e
    simp only [amplitude, pow_one] at a
    have f := mul_left_cancel₀ (by linarith : (1:ℝ)-3*d/4 ≠ 0) a
    exact ⟨rfl,by linarith⟩
  · exact (crossed_strict he hd' hr' hq hq' a.symm l).ne b.symm |>.elim

end MixedTopology.Proof
