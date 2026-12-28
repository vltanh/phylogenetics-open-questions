module

public import FixedTierMixing.Moments

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

/-- `lem:decay` -/
theorem reversible_decay {V : Type*} [Fintype V] (P : Kernel V) (μ : V → ℝ)
    (p : Reversible P μ) (h : ℝ) (hold : ∀ x, h ≤ P x x) (f : V → ℝ) :
    second μ (act P f) + h * energy P μ f ≤ second μ f := by
  calc
    _ ≤ ∑ x, μ x * act P (fun y => (f y)^2) x := by
      unfold second energy
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      have b := mul_le_mul_of_nonneg_left (local_decay p.toMarkov x f h (hold x)) (p.full x).le
      unfold localEnergy
      simp_rw [mul_assoc (μ x) (P x _),← mul_sum]
      nlinarith only [b]
    _ = _ := invariant p _

variable {V : Type*} [Fintype V] {P : Kernel V} {μ : V → ℝ} {A h : ℝ}

lemma contract (p : Reversible P μ) (hold : ∀ x, h ≤ P x x)
    (comp : Comparison P μ A) (a : 0 < A) (b : 0 ≤ h) (f : V → ℝ)
    (zero : ∑ x, μ x * f x = 0) :
    second μ (act P f) ≤ (1 - h / A) * second μ f := by
  have hc := centered p comp f zero
  have hd := reversible_decay P μ p h hold f
  rw [sub_mul,one_mul,div_mul_eq_mul_div,le_sub_iff_add_le]
  apply le_trans _ hd
  apply add_le_add le_rfl
  rw [div_le_iff₀ a]
  nlinarith only [mul_le_mul_of_nonneg_left hc b]

variable [DecidableEq V]

noncomputable def error (P : Kernel V) (μ : V → ℝ) (t : ℕ) (x y : V) :=
  distribution P t x y / μ y - 1

lemma error_eq (p : Reversible P μ) (t : ℕ) (x y : V) :
    μ y * error P μ t x y = distribution P t x y - μ y := by
  rw [error,mul_sub,mul_div_cancel₀ _ (p.full _).ne',mul_one]

lemma evolve (p : Reversible P μ) (t : ℕ) (x : V) :
    error P μ (t+1) x = act P (error P μ t x) := by
  funext y
  apply mul_left_cancel₀ (p.full y).ne'
  rw [error_eq p,distribution,act,mul_sum]
  simp_rw [← mul_assoc,p.balance y _,mul_right_comm (μ _) _ (error P μ t x _),
    error_eq p,mul_comm (distribution P t x _ - _),mul_sub,sum_sub_distrib]
  simp_rw [mul_comm (P _ _),p.balance _ y,mul_comm (μ y),← sum_mul,p.rows,one_mul]

lemma error_zero (p : Reversible P μ) (total : ∑ y, μ y = 1) (t : ℕ) (x : V) :
    ∑ y, μ y * error P μ t x y = 0 := by
  induction t with
  | zero => simp [error_eq p,distribution,sum_sub_distrib,total]
  | succ t ih => rw [evolve p,invariant p,ih]

lemma initial (p : Reversible P μ) (total : ∑ y, μ y = 1) (x : V) :
    second μ (error P μ 0 x) ≤ 1 / μ x := by
  have he (y : V) : μ y * (error P μ 0 x y)^2 =
      (if y = x then 1 / μ x - 2 else 0) + μ y := by
    by_cases hy : y = x
    · subst y
      simp only [error,distribution,↓reduceIte]
      field_simp [(p.full x).ne']
      ring
    simp [error,distribution,hy]
  simp only [second,he,sum_add_distrib,total,sum_ite_eq',mem_univ,↓reduceIte]
  linarith

lemma tv_second (p : Reversible P μ) (total : ∑ y, μ y = 1) (t : ℕ) (x : V) :
    4 * (tv P μ t x)^2 ≤ second μ (error P μ t x) := by
  have he (y : V) : μ y * |error P μ t x y| = |distribution P t x y - μ y| := by
    rw [← error_eq p,abs_mul,abs_of_pos (p.full y)]
  have hc := weighted_square univ μ (fun y => |error P μ t x y|) (fun y => (p.full y).le)
  simp only [he,total,sq_abs,one_mul] at hc
  unfold tv second
  nlinarith only [hc]

end FixedTierMixing.Proof
