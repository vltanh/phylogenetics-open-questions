module

public import FixedTierMixing.Blocks

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Kernel V} {μ : V → ℝ}

lemma cap_outside (p : Markov P) (S : Finset V) (t s : ℕ) (x : V) (C : ℝ)
    (cap : ∀ y, cappedWait P S t y ≤ C) :
    (∑ y, distribution P s x y * cappedWait P S t y) ≤
      (1 - ∑ y ∈ S, distribution P s x y) * C := by
  have hs (y) (hy : y ∈ S) : cappedWait P S t y = 0 := by
    cases t <;> simp [cappedWait,hy]
  have hm : 1 - ∑ y ∈ S, distribution P s x y = ∑ y ∈ Sᶜ, distribution P s x y := by
    rw [sub_eq_iff_eq_add,add_comm,sum_add_sum_compl,mass_one p]
  rw [hm,sum_mul]
  conv_lhs => rw [← sum_add_sum_compl S]
  rw [sum_eq_zero (fun y hy => by rw [hs y hy,mul_zero]),zero_add]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (cap y) (dist_pos p s x y)

lemma cap_all (p : Markov P) (total : ∑ y, μ y = 1) (S : Finset V)
    (prob : ℝ) (pos : 0 < prob) (mass : ∑ y ∈ S, μ y = prob) (s : ℕ) (hs : 0 < s)
    (close : ∀ y, tv P μ s y ≤ prob/2) (t : ℕ) (x : V) :
    cappedWait P S t x ≤ 2*s/prob := by
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    by_cases ht : t < s
    · have b := cap_skip p S 0 t x
      simp only [zero_add,cappedWait,mul_zero,sum_const_zero,add_zero] at b
      have v : 0 ≤ ∑ y ∈ S, distribution P s x y :=
        sum_nonneg (fun _ _ => dist_pos p _ _ _)
      have l := (tv_set p total x s S).trans (close x)
      rw [mass] at l
      have up : (∑ y ∈ S, distribution P s x y) ≤ 1 :=
        (sum_le_univ_sum_of_nonneg (dist_pos p s x)).trans (mass_one p s x).le
      refine b.trans ?_
      rw [le_div_iff₀ pos]
      have t' : (t : ℝ) ≤ s := by exact_mod_cast ht.le
      nlinarith
    have lower := (tv_set p total x s S).trans (close x)
    rw [mass] at lower
    have j := cap_skip p S (t-s) s x
    rw [Nat.sub_add_cancel (by omega)] at j
    refine j.trans ((add_le_add le_rfl
      (cap_outside p S _ _ _ _ (ih (t-s) (by omega)))).trans ?_)
    have h := mul_le_mul_of_nonneg_right lower
      (show 0 ≤ 2*(s : ℝ)/prob by positivity)
    field_simp at h ⊢
    nlinarith

/-- `lem:cost` -/
theorem expected_return {V : Type*} [Fintype V] [DecidableEq V]
    (P : Kernel V) (μ : V → ℝ) (p : Markov P) (total : ∑ y, μ y = 1) (S : Finset V)
    (prob : ℝ) (pos : 0 < prob) (mass : ∑ y ∈ S, μ y = prob) (s : ℕ) (hs : 0 < s)
    (close : ∀ y, tv P μ s y ≤ prob/2) (x : V) :
    returnTime P S x ≤ 1 + 2*s/prob := by
  apply ciSup_le
  intro t
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ y, P x y * (2*s/prob) := sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (cap_all p total S prob pos mass s hs close t y) (p.pos _ _)
    _ = _ := by rw [← sum_mul,p.rows,one_mul]

end FixedTierMixing.Proof
