module
public import FairLCS.Cube
import Mathlib.Tactic
@[expose] public noncomputable section
namespace FairLCS
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι]

theorem kernel (x y : Cube ι) :
    ∑ s : Finset ι, walsh s x * walsh s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  have all : (univ : Finset ι).powerset = univ := by ext; simp
  have prod := prod_one_add (f := fun i => sgn x i * sgn y i) univ
  rw [all] at prod
  simp only [prod_mul_distrib] at prod
  unfold walsh
  rw [← prod]
  split
  next h =>
    subst y
    norm_num [← sq, Cube]
  next h =>
    obtain ⟨i, ne⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases a : x i <;> cases b : y i <;> simp [a,b,sgn] at ne ⊢

theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, coef f s * walsh s x = f x := by
  unfold coef av
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, kernel]
  simp [mul_ite]

theorem parseval (f : Cube ι → ℝ) :
    av (fun x => f x ^ 2) = ∑ s, coef f s ^ 2 := by
  calc
    _ = av (fun x => ∑ s, coef f s * (f x * walsh s x)) := by
      apply av_eq
      intro x
      simp_rw [mul_left_comm (coef f _) (f x), ← mul_sum, inversion, sq]
    _ = _ := by
      rw [av_sum]
      simp only [av_mul, sq]
      rfl

theorem centered (f : Cube ι → ℝ) :
    variance f = ∑ s : Finset ι, if s = ∅ then 0 else coef f s ^ 2 := by
  have split : (∑ s, coef f s ^ 2) = (av f)^2 +
      ∑ s : Finset ι, if s = ∅ then 0 else coef f s ^ 2 := by
    have h : coef f ∅ = av f := by simp [coef, walsh]
    rw [← h, ← sum_ite_eq' univ ∅ (fun s => coef f s ^ 2) |>.trans (ite_eq_left (mem_univ _))]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    split <;> simp
  have c : variance f = av (fun x => f x ^ 2 - 2 * av f * f x + (av f)^2) := by
    apply av_eq
    intro x
    ring
  rw [c, av_add, av_sub, av_mul, av_const, parseval, split]
  ring

omit [Fintype ι] in
theorem walsh_turn (s : Finset ι) (i : ι) (x : Cube ι) :
    walsh s (turn i x) = (if i ∈ s then (-1:ℝ) else 1) * walsh s x := by
  have e : ∀ k, sgn (turn i x) k = (if k = i then (-1:ℝ) else 1) * sgn x k := by
    intro k
    rw [sgn_turn]
    split <;> simp
  simp only [walsh, e, prod_mul_distrib, prod_ite_eq']

theorem flip_coef (f : Cube ι → ℝ) (i : ι) (s : Finset ι) :
    coef (fun x => f x - f (turn i x)) s = if i ∈ s then 2 * coef f s else 0 := by
  unfold coef
  simp only [sub_mul, av_sub]
  rw [← av_turn i (fun x => f (turn i x) * walsh s x)]
  simp only [turn_turn, walsh_turn, mul_left_comm (f _) (if _ then _ else _), av_mul]
  split <;> ring

theorem flip_energy (f : Cube ι → ℝ) (i : ι) :
    av (fun x => (grad f i x)^2) =
      ∑ s : Finset ι, if i ∈ s then 4 * coef f s ^ 2 else 0 := by
  simp only [grad, mul_pow, sgn_sq, one_mul]
  rw [parseval (fun x => f x - f (turn i x))]
  apply sum_congr rfl
  intro s _
  rw [flip_coef]
  split <;> ring

theorem noOdd (f : Cube ι → ℝ) (even : ∀ x, f (neg x) = f x)
    (s : Finset ι) (odd : Odd s.card) : coef f s = 0 := by
  have negneg : Function.Involutive (neg (ι := ι)) := by
    intro x
    ext i
    simp [neg]
  have e : ∀ x : Cube ι, walsh s (neg x) = (-1:ℝ) * walsh s x := by
    intro x
    have a : ∀ i, sgn (neg x) i = (-1:ℝ) * sgn x i := by
      intro i
      cases hx : x i <;> simp [sgn, neg, hx]
    simp only [walsh, a, prod_mul_distrib, prod_const, odd.neg_one_pow]
  have eq := av_invol neg negneg (fun x => f x * walsh s x)
  simp only [even, e, mul_left_comm (f _) (-1), av_mul] at eq
  unfold coef
  linarith

end FairLCS
