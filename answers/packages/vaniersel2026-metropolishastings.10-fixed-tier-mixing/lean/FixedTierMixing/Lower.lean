module

public import FixedTierMixing.Metropolis

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
  {P Q : Kernel V} {μ : V → ℝ}

lemma mass_one (p : Markov P) (t : ℕ) (x : V) :
    ∑ y, distribution P t x y = 1 := by
  induction t with
  | zero => simp [distribution]
  | succ t ih =>
    simp only [distribution]
    rw [sum_comm]
    simp only [← mul_sum,p.rows,mul_one,ih]

lemma dist_pos (p : Markov P) (t : ℕ) (x y : V) : 0 ≤ distribution P t x y := by
  induction t generalizing y with
  | zero => rw [distribution]; split <;> norm_num
  | succ t ih =>
    rw [distribution]
    exact sum_nonneg fun z _ => mul_nonneg (ih z) (p.pos z y)

lemma tv_point (p : Markov P) (total : ∑ y, μ y = 1) (x y : V) (t : ℕ) :
    distribution P t x y - μ y ≤ tv P μ t x := by
  let f := fun z => distribution P t x z - μ z
  have sum0 : ∑ z, f z = 0 := by
    simp [f,sum_sub_distrib,mass_one p,total]
  have tail : -(∑ z ∈ univ.erase y, f z) ≤ ∑ z ∈ univ.erase y, |f z| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ _ => neg_le_abs _
  rw [← add_sum_erase _ _ (mem_univ y)] at sum0
  change f y ≤ (∑ z, |f z|) / 2
  rw [← add_sum_erase _ _ (mem_univ y)]
  linarith [le_abs_self (f y)]

lemma stay_lower (p : Markov P) (x : V) (t : ℕ) :
    1 - t * (1 - P x x) ≤ distribution P t x x := by
  induction t with
  | zero => simp [distribution]
  | succ t ih =>
    rw [distribution,Nat.cast_succ]
    refine le_trans ?_ (single_le_sum (f:=fun y => distribution P t x y * P y x)
      (fun y _ => mul_nonneg (dist_pos p _ _ _) (p.pos _ _)) (mem_univ x))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (p.pos _ _))
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (sq_nonneg (1 - P x x))]

lemma exit_le (pos : ∀ x, 0 < μ x) (Q : Kernel V) (x : V) :
    1 - metropolis Q μ x x ≤ (∑ y ∈ univ.erase x, μ y * Q y x) / μ x := by
  rw [metropolis,ite_eq_left rfl,sub_sub_cancel,sum_div]
  exact sum_le_sum fun y _ => div_le_div_of_nonneg_right (min_le_right _ _) (pos x).le

/-- `thm:slow` -/
theorem mh_bottleneck {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Kernel V) (q : Markov Q) (μ : V → ℝ) (pos : ∀ x, 0 < μ x)
    (total : ∑ y, μ y = 1) (x : V) (t : ℕ) :
    1 - μ x - t * ((∑ y ∈ univ.erase x, μ y * Q y x) / μ x) ≤
      tv (metropolis Q μ) μ t x := by
  have p := (metropolis_law Q q μ pos).1.toMarkov
  have h := mul_le_mul_of_nonneg_left (exit_le pos Q x) (Nat.cast_nonneg (α:=ℝ) t)
  exact le_trans (by linarith [stay_lower p x t]) (tv_point p total x x t)

end FixedTierMixing.Proof
