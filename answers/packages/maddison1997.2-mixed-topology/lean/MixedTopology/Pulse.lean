module

public import MixedTopology.Rates

@[expose] public noncomputable section

namespace MixedTopology.Proof
open Finset

variable {I : Type*} [Fintype I] (n : ℕ) (M : I → I → ℝ)

theorem off_bound (hm : Rows n M) (x : I → ℝ) (i : I)
    (h : ∀ j, |x j| ≤ |x i|) :
    |∑ j, M i j * x j| ≤ outside n * |x i| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← hm.2 i,sum_mul]
  exact sum_le_sum fun j _ => by
    rw [abs_mul,abs_of_nonneg (hm.1 i j)]
    exact mul_le_mul_of_nonneg_left (h j) (hm.1 i j)

theorem peak (x : I → ℝ) (hx : x ≠ 0) :
    ∃ i, 0 < |x i| ∧ ∀ j, |x j| ≤ |x i| := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun p => |x p|) ⟨j,mem_univ _⟩
  exact ⟨i,(abs_pos.2 hj).trans_le (hi j (mem_univ j)), fun k => hi k (mem_univ k)⟩

theorem pulse_ne (hn : 3 ≤ n) (hm : Rows n M) {h : ℝ} (ha : 0 ≤ h) (hb : h < 1)
    (x : I → ℝ) (hx : x ≠ 0) : pulse n M h x ≠ 0 := by
  obtain ⟨i,hp,hi⟩ := peak x hx
  have d := dominance n h hn ha hb
  have hpos := (mul_nonneg ha (count_ineq n hn).1).trans d.le
  intro he
  have hz : stay n h * x i + h * ∑ j, M i j * x j = 0 := congrFun he i
  have e := congrArg abs (eq_neg_of_add_eq_zero_left hz)
  rw [abs_mul, abs_of_nonneg hpos, abs_neg, abs_mul, abs_of_nonneg ha] at e
  have a := mul_le_mul_of_nonneg_left (off_bound n M hm x i hi) ha
  rw [← mul_assoc] at a
  exact (mul_lt_mul_of_pos_right d hp).not_ge (e.le.trans a)

theorem pulse_injective (hn : 3 ≤ n) (hm : Rows n M) {h : ℝ} (ha : 0 ≤ h) (hb : h < 1) :
    Function.Injective (pulse n M h) := by
  intro x y he
  by_contra hne
  apply pulse_ne n M hn hm ha hb (x-y) (sub_ne_zero.mpr hne)
  funext i
  have hz := congrFun he i
  simp only [pulse,Pi.sub_apply,Pi.zero_apply,mul_sub,sum_sub_distrib] at hz ⊢
  linarith

theorem recover_rate (hn : 3 ≤ n) (hm : Rows n M)
    (x : I → ℝ) (hx : x ≠ 0) (h g : ℝ) (he : pulse n M h x = pulse n M g x) :
    h = g := by
  obtain ⟨i,hp,hi⟩ := peak x hx
  have lt := (off_bound n M hm x i hi).trans_lt
    (mul_lt_mul_of_pos_right (count_ineq n hn).2.1 hp)
  have nz : (∑ j, M i j * x j) - (3/n)*x i ≠ 0 := by
    intro h0
    rw [sub_eq_zero.mp h0,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 3/n)] at lt
    exact lt_irrefl _ lt
  have e := congrFun he i
  unfold pulse stay at e
  rw [show 3*h/(n:ℝ) = h*(3/n) by ring, show 3*g/(n:ℝ) = g*(3/n) by ring] at e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (h-g)*((∑ j, M i j*x j)-(3/n)*x i)=0 from by linarith)).resolve_right nz

theorem panel_injective (hn : 3 ≤ n) (hm : Rows n M) {h : ℝ} (ha : 0 ≤ h) (hb : h < 1)
    (t : ℕ) : Function.Injective (fun x => panel n M h x t) := by
  induction t with
  | zero => exact fun _ _ e => e
  | succ t ih => exact (pulse_injective n M hn hm ha hb).comp ih

theorem consecutive (hn : 3 ≤ n) (hm : Rows n M) {h g : ℝ} (ha : 0 ≤ h) (hb : h < 1)
    (x y : I → ℝ) (hx : x ≠ 0) (t : ℕ)
    (a : panel n M h x t = panel n M g y t)
    (b : panel n M h x (t+1) = panel n M g y (t+1)) : h = g ∧ x = y := by
  have hne : panel n M h x t ≠ 0 := by
    clear a b
    induction t with
    | zero => exact hx
    | succ t ih => exact pulse_ne n M hn hm ha hb _ ih
  rw [panel, panel, ← a] at b
  have e := recover_rate n M hn hm _ hne h g b
  subst g
  exact ⟨rfl,panel_injective n M hn hm ha hb t a⟩

end MixedTopology.Proof
