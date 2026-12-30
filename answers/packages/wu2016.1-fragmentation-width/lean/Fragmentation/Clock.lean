module

public import Fragmentation.ClockDefs

@[expose] public section

noncomputable section
open Finset

namespace Fragmentation

theorem pairs_gap (s d : ℕ) (hs : 0 < s) : pairs s < pairs (s+d+1) := by
  unfold pairs
  apply Nat.cast_lt.mpr
  induction d with
  | zero => simp [Nat.choose_succ_succ, hs]
  | succ d ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right]
      exact ih.trans_le (Nat.le_add_left _ _)

theorem clock_zero (s : ℕ) (t : ℝ) : clock s 0 t = survival s t := by
  exact (Real.exp_natCast_mul (s.choose 2) (-t)).symm

theorem clock_next (s d : ℕ) (t : ℝ) :
    clock s (d+1) t = (clock s d t - clock (s+1) d t) / (pairs (s+d+1) - pairs s) := by
  simp [clock, kernel]

theorem clock_start (s d : ℕ) : clock s d 0 = if d = 0 then 1 else 0 := by
  induction d generalizing s with
  | zero => simp [clock_zero, survival]
  | succ d ih => simp [clock_next, ih]

theorem survival_deriv (a : ℕ) (u : ℝ) :
    HasDerivAt (survival a) (-(survival a u * pairs a)) u := by
  apply ((hasDerivAt_id' u).neg.const_mul (pairs a)).exp.congr_deriv
  simp [survival]

private theorem rates (s d : ℕ) (hs : 0 < s) (t : ℝ) :
    (if d = 0 then 0 else clock s (d-1) t) - pairs (s+d) * clock s d t =
    (if d = 0 then 0 else clock (s+1) (d-1) t) - pairs s * clock s d t := by
  cases d with
  | zero => simp
  | succ d =>
      have h := sub_ne_zero.mpr (pairs_gap s d hs).ne'
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_succ, Nat.succ_sub_one, clock_next]
      field_simp
      ring

theorem clock_deriv (s d : ℕ) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (clock s d)
      ((if d = 0 then 0 else clock s (d-1) t) - pairs (s+d) * clock s d t) t := by
  induction d generalizing s with
  | zero =>
      have he : clock s 0 = survival s := funext (clock_zero s)
      simpa [he, mul_comm] using survival_deriv s t
  | succ d ih =>
      have left := ih s hs
      rw [rates s d hs] at left
      have right := ih (s+1) (by omega)
      have h := (left.sub right).div_const (pairs (s+d+1) - pairs s)
      rw [show s+1+d = s+d+1 by omega] at h
      have he : clock s (d+1) = fun u =>
          (clock s d u - clock (s+1) d u) / (pairs (s+d+1) - pairs s) :=
        funext (clock_next s d)
      rw [he]
      apply h.congr_deriv
      have hn := sub_ne_zero.mpr (pairs_gap s d hs).ne'
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.add_succ]
      field_simp
      ring

theorem clock_continuous (s d : ℕ) (hs : 0 < s) : Continuous (clock s d) :=
  continuous_iff_continuousAt.mpr fun t => (clock_deriv s d hs t).continuousAt

/-- `thm:clock` The divided difference equals the prescribed waiting integral. -/
theorem clock_integral (s d : ℕ) (hs : 0 < s) (t : ℝ) :
    clock s d t = waiting s d t := by
  induction d generalizing t with
  | zero => exact clock_zero s t
  | succ d ih =>
      rw [waiting]
      simp_rw [← ih]
      let a := s+d+1
      let F := fun u => -survival a u * clock s (d+1) (t-u)
      have hc : Continuous (fun u => survival a u * clock s d (t-u)) :=
        (continuous_iff_continuousAt.mpr (fun u => (survival_deriv a u).continuousAt)).mul
          ((clock_continuous s d hs).comp (continuous_const.sub continuous_id'))
      have hd (u : ℝ) : HasDerivAt F (survival a u * clock s d (t-u)) u := by
        have h := (clock_deriv s (d+1) hs (t-u)).comp u ((hasDerivAt_id' u).const_sub t)
        apply ((survival_deriv a u).neg.mul h).congr_deriv
        simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Function.comp_apply, Pi.neg_apply,
          show s+(d+1) = a by rfl]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        (hc.intervalIntegrable 0 t)]
      simp [F, clock_start, survival]

/-- `thm:clock` Invalid event indices receive zero weight. -/
theorem history_integral (t : ℝ) :
    history (Real.exp (-t)) = eventIntegral t := by
  funext a d
  unfold history eventIntegral
  split
  · exact clock_integral (a-d) d (by omega) t
  · rfl

/-- `prop:root` Infinite duration excludes exits with several lineages. -/
theorem stop_early (s d : ℕ) (hs : 1 < s) : kernel 0 s d = 0 := by
  induction d generalizing s with
  | zero => exact zero_pow (Nat.choose_pos (show 2 ≤ s by omega)).ne'
  | succ d ih => rw [kernel, ih s hs, ih (s+1) (by omega), sub_zero, zero_div]

/-- `prop:root` The weight of a completed order is the product of reciprocal rates. -/
theorem root_history (d : ℕ) : kernel 0 1 d = ∏ j ∈ range d, (pairs (j+2))⁻¹ := by
  induction d with
  | zero => simp [kernel]
  | succ d ih =>
      rw [kernel, ih, stop_early _ _ (by omega), sub_zero, prod_range_succ]
      simp [pairs, div_eq_mul_inv, show 1+d+1 = d+2 by omega]

end Fragmentation
