module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

section

variable {Ω : Type} [Fintype Ω] {P : Kernel Ω} {p q : Distribution Ω}

private theorem run_pmf [DecidableEq Ω] (hP : stochastic P) (x : Ω) (t : ℕ) :
    pmf (run P x t) := by
  induction t with
  | zero =>
    constructor
    · intro y
      simp only [run]
      split <;> norm_num
    · simp [run]
  | succ t ih =>
    rw [run]
    constructor
    · exact fun y => sum_nonneg fun u _ => mul_nonneg (ih.1 u) ((hP u).1 y)
    · unfold advance
      rw [sum_comm]
      simp only [← mul_sum, fun u => (hP u).2, mul_one, ih.2]

private theorem average_drift [DecidableEq Ω] {V : Ω → ℝ} {z : Ω} {a h : ℝ}
    (hp : pmf p) (hd : drift P V z a h) :
    h * (1 - p z) + ∑ y, advance P p y * V y ≤ (∑ x, p x * V x) + a := by
  have he : (∑ y, advance P p y * V y) = ∑ x, p x * ∑ y, P x y * V y := by
    simp only [advance, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have hb : (∑ x, p x * (if x = z then 0 else h)) = h * (1 - p z) := by
    rw [← add_sum_erase univ _ (mem_univ z)]
    simp only [ite_true, mul_zero, zero_add]
    calc
      _ = ∑ x ∈ univ.erase z, p x * h := by
        refine sum_congr rfl fun x hx => ?_
        rw [ite_eq_right (mem_erase.mp hx).1]
      _ = _ := by rw [← sum_mul, sum_erase_eq_sub (mem_univ z), hp.2, mul_comm]
  have step := sum_le_sum (s := univ) fun x _ =>
    mul_le_mul_of_nonneg_left (hd x) (hp.1 x)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at step
  rw [hb, ← sum_mul, hp.2, one_mul] at step
  rw [he]
  linarith only [step]

private theorem tv_off_point [DecidableEq Ω] (hp : pmf p) (hq : pmf q) (z : Ω) :
    tv p q ≤ (1 - p z) + (1 - q z) := by
  have hz : |p z - q z| ≤ ∑ y ∈ univ.erase z, |p y - q y| := by
    apply le_trans _ (abs_sum_le_sum_abs (fun y => p y - q y) _)
    rw [sum_sub_distrib, sum_erase_eq_sub (mem_univ z), sum_erase_eq_sub (mem_univ z),
      hp.2, hq.2, sub_sub_sub_cancel_left, abs_sub_comm]
  have hs : (∑ y ∈ univ.erase z, |p y - q y|) ≤ (1 - p z) + (1 - q z) := by
    calc
      _ ≤ ∑ y ∈ univ.erase z, (p y + q y) := by
        refine sum_le_sum fun y _ => ?_
        simpa only [abs_of_nonneg (hp.1 y), abs_of_nonneg (hq.1 y)] using abs_sub (p y) (q y)
      _ = _ := by
        rw [sum_add_distrib, sum_erase_eq_sub (mem_univ z), sum_erase_eq_sub (mem_univ z),
          hp.2, hq.2]
  rw [tv, ← add_sum_erase univ _ (mem_univ z)]
  linarith only [hz, hs]

private theorem tv_contract (hP : stochastic P) (p q : Distribution Ω) :
    tv (advance P p) (advance P q) ≤ tv p q := by
  unfold tv
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ y, |∑ x, (p x - q x) * P x y| := by
      simp only [advance, sub_mul, sum_sub_distrib]
    _ ≤ ∑ y, ∑ x, |(p x - q x) * P x y| :=
      sum_le_sum fun y _ => abs_sum_le_sum_abs _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      simp only [abs_mul, fun y => abs_of_nonneg ((hP x).1 y), ← mul_sum, (hP x).2, mul_one]

end

/-- **Equation 13** (`eq:average`). Distance to stationarity from an averaged drift inequality. -/
theorem average_mixes {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {P : Kernel Ω} {π : Distribution Ω} {V : Ω → ℝ} {z : Ω} {a h L : ℝ}
    (hP : stochastic P) (hπ : pmf π) (hs : stationary P π)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L) (hh : 0 < h) (hd : drift P V z a h)
    (t : ℕ) (ht : 0 < t) (hc : L + 2*a*t ≤ (t:ℝ)*h/8) (x : Ω) :
    tv (run P x t) π ≤ 1/8 := by
  have hstat : advance P π = π := funext hs
  have hπz : h * (1 - π z) ≤ a := by
    have hstep := average_drift hπ hd
    rw [hstat] at hstep
    linarith only [hstep]
  have hbound (m : ℕ) : (m:ℝ) * h * tv (run P x m) π + ∑ y, run P x m y * V y ≤
      V x + 2 * a * m := by
    induction m with
    | zero => simp [run, ite_mul]
    | succ m ih =>
      have hp := run_pmf hP x m
      have hstep := average_drift hp hd
      have htv := mul_le_mul_of_nonneg_left (tv_off_point hp hπ z) hh.le
      have hcost : h * tv (run P x m) π + ∑ y, advance P (run P x m) y * V y ≤
          (∑ y, run P x m y * V y) + 2 * a := by
        linarith only [htv, hstep, hπz]
      have hdec := tv_contract hP (run P x m) π
      rw [hstat] at hdec
      have hweighted := mul_le_mul_of_nonneg_left hdec (show 0 ≤ ((m:ℝ) + 1) * h by positivity)
      rw [Nat.cast_succ, run]
      linarith only [ih, hweighted, hcost]
  have hnonneg : 0 ≤ ∑ y, run P x t y * V y :=
    sum_nonneg fun y _ => mul_nonneg ((run_pmf hP x t).1 y) (hv y).1
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) * h by positivity)
  linarith only [hbound t, hnonneg, (hv x).2, hc]

end NNISPRGap
