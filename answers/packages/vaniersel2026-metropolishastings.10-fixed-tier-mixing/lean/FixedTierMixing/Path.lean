module

public import FixedTierMixing.Walk
public import FixedTierMixing.Moments

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

lemma chain_step (b a c l E H : ℝ) (hb : 0 < b) (hl : 0 ≤ l)
    (hp : 0 ≤ H) (step : b*a^2 ≤ E) (tail : b*c^2 ≤ l*H) :
    b*(a+c)^2 ≤ (l+1)*(E+H) := by
  rcases hl.eq_or_lt with he|hl
  · subst l
    have : c = 0 := by
      by_contra hne
      have := mul_pos hb (sq_pos_of_ne_zero hne)
      linarith
    rw [this,add_zero,zero_add,one_mul]
    exact step.trans (le_add_of_nonneg_right hp)
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [mul_nonneg hb.le (sq_nonneg (l*a-c)),
    mul_le_mul_of_nonneg_left step (show 0 ≤ l*(l+1) by positivity),
    mul_le_mul_of_nonneg_left tail (show 0 ≤ l+1 by positivity)]

variable {V : Type*} [Fintype V] {N : V → Finset V} {P : Kernel V}
    {μ : V → ℝ} {b : ℝ}

lemma single_edge (p : Reversible P μ) (low : EdgeFloor P μ N b)
    (f : V → ℝ) {x y : V} (hy : y ∈ N x) :
    b * (f y - f x)^2 ≤ localEnergy P μ f x := by
  refine (mul_le_mul_of_nonneg_right (low x y hy) (sq_nonneg _)).trans ?_
  exact single_le_sum (f:=fun z => μ x * P x z * (f z - f x)^2)
    (fun z _ => mul_nonneg (mul_nonneg (p.full _).le (p.pos _ _)) (sq_nonneg _)) (mem_univ y)

/-- `lem:path` -/
theorem localized_path {V : Type*} [Fintype V] (N : V → Finset V) (P : Kernel V)
    (μ : V → ℝ) (p : Reversible P μ) (b : ℝ) (hb : 0 < b)
    (low : EdgeFloor P μ N b) (f : V → ℝ) (S : Finset V) (l : ℕ) (x y : V)
    (w : Reach N S l x y) :
    b * (f y - f x)^2 ≤ (l : ℝ) * ∑ u ∈ S, localEnergy P μ f u := by
  induction l generalizing x S with
  | zero =>
    cases w
    simp
  | succ l ih =>
    have ne : 0 ≤ ∑ u ∈ S, localEnergy P μ f u :=
      sum_nonneg fun _ _ => local_nonneg p f _
    cases w with
    | same =>
      rw [sub_self,zero_pow (by decide),mul_zero]
      exact mul_nonneg (by positivity) ne
    | @cons _ _ u _ hx hu rest =>
      rcases reach_erase rest x with tail|short
      · have step := single_edge p low f hu
        have tail' := ih _ _ tail
        rw [← add_sum_erase S _ hx,Nat.cast_succ]
        have h := chain_step _ _ _ _ _ _ hb (Nat.cast_nonneg l)
          (sum_nonneg fun _ _ => local_nonneg p f _) step tail'
        rwa [add_comm (f u - f x),sub_add_sub_cancel] at h
      refine (ih _ _ short).trans (mul_le_mul_of_nonneg_right ?_ ne)
      exact_mod_cast Nat.le_succ l

end FixedTierMixing.Proof
