module

public import FixedTierMixing.TraceDefs
public import FixedTierMixing.Moments

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {P : Kernel V} {μ : V → ℝ} {B : ℝ}

lemma green_row (p : Reversible P μ) (f g : V → ℝ) :
    green P μ f g = ∑ x, ∑ y, μ x * P x y * ((f x - f y) * g x) := by
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ y, μ x * g x * (P x y * f x - P x y * f y) := by
      rw [← mul_sum,sum_sub_distrib,← sum_mul,p.rows,one_mul]
      rfl
    _ = _ := sum_congr rfl fun _ _ => by ring

lemma green_pair (p : Reversible P μ) (f g : V → ℝ) :
    2 * green P μ f g =
    ∑ x, ∑ y, μ x * P x y * ((f x - f y) * (g x - g y)) := by
  rw [two_mul,green_row p f g]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [p.balance x y]; ring

lemma green_symm (p : Reversible P μ) (f g : V → ℝ) :
    green P μ f g = green P μ g f := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [green_pair p,green_pair p]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma green_energy (p : Reversible P μ) (f : V → ℝ) :
    2 * green P μ f f = energy P μ f := by
  rw [green_pair p]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma constant_of_no_energy (p : Reversible P μ) (comp : Comparison P μ B)
    (f : V → ℝ) (h : energy P μ f = 0) : ∀ x y, f x = f y := by
  obtain ⟨c,hc⟩ := comp f
  rw [h,mul_zero] at hc
  have eq (x : V) : f x = c := by
    have hh := (single_le_sum (f := fun z => μ z * (f z - c)^2)
      (fun i _ => mul_nonneg (p.full i).le (sq_nonneg _)) (mem_univ x)).trans hc
    have hz := nonpos_of_mul_nonpos_right hh (p.full x)
    nlinarith
  exact fun x y => (eq x).trans (eq y).symm

lemma nonnegative_extension (p : Reversible P μ) (comp : Comparison P μ B)
    (S : Set V) (s : S.Nonempty) (f : V → ℝ)
    (bd : ∀ x ∈ S, 0 ≤ f x) (eq : ∀ x ∉ S, act P f x = f x) : ∀ x, 0 ≤ f x := by
  let g : V → ℝ := fun x => min (f x) 0
  have z : green P μ f g = 0 := by
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ S
    · simp [g,min_eq_right (bd x hx)]
    · simp [eq x hx]
  have h : energy P μ g ≤ 2 * green P μ f g := by
    rw [green_pair p]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p.full x).le (p.pos x y))
    simp only [g]
    rcases le_total (f x) 0 with hx | hx <;> rcases le_total (f y) 0 with hy | hy
    · rw [min_eq_left hx,min_eq_left hy]; nlinarith
    · rw [min_eq_left hx,min_eq_right hy]; nlinarith
    · rw [min_eq_right hx,min_eq_left hy]; nlinarith
    · rw [min_eq_right hx,min_eq_right hy]; nlinarith
  rw [z,mul_zero] at h
  obtain ⟨x,hx⟩ := s
  intro y
  have t := constant_of_no_energy p comp g (le_antisymm h (energy_nonneg p g)) x y
  exact (min_le_left (f y) 0).trans' (by simpa [g,min_eq_right (bd x hx)] using t.le)

end FixedTierMixing.Proof
