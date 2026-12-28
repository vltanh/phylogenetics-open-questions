module

public import FixedTierMixing.WaitDefs
public import FixedTierMixing.Lower

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing.Proof

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Kernel V} {μ : V → ℝ}

lemma tv_set (p : Markov P) (total : ∑ y, μ y = 1) (x : V) (t : ℕ) (S : Finset V) :
    (∑ y ∈ S, μ y) - (∑ y ∈ S, distribution P t x y) ≤ tv P μ t x := by
  let f := fun y => distribution P t x y - μ y
  have zero : ∑ y, f y = 0 := by
    simp [f,sum_sub_distrib,mass_one p,total]
  have up : (∑ y ∈ Sᶜ, f y) ≤ ∑ y ∈ Sᶜ, |f y| :=
    sum_le_sum fun _ _ => le_abs_self _
  have down : -(∑ y ∈ S, f y) ≤ ∑ y ∈ S, |f y| := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun _ _ => neg_le_abs _
  rw [← sum_add_sum_compl S] at zero
  rw [← neg_sub,← sum_sub_distrib]
  change -(∑ y ∈ S, f y) ≤ (∑ y, |f y|) / 2
  rw [← sum_add_sum_compl S]
  linarith

lemma cap_nonneg (p : Markov P) (S : Finset V) (t : ℕ) (x : V) :
    0 ≤ cappedWait P S t x := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    rw [cappedWait]
    exact ite_nonneg le_rfl (add_nonneg zero_le_one
      (sum_nonneg fun y _ => mul_nonneg (p.pos _ _) (ih y)))

lemma cap_one (p : Markov P) (S : Finset V) (t : ℕ) (x : V) :
    cappedWait P S (t+1) x ≤ 1 + act P (cappedWait P S t) x := by
  rw [cappedWait]
  split
  · exact add_nonneg zero_le_one (sum_nonneg fun y _ =>
      mul_nonneg (p.pos _ _) (cap_nonneg p S t y))
  exact le_rfl

lemma walk_action (P : Kernel V) (f : V → ℝ) (x : V) (s : ℕ) :
    ∑ y, distribution P s x y * act P f y =
      ∑ y, distribution P (s+1) x y * f y := by
  simp only [distribution,act,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma cap_skip (p : Markov P) (S : Finset V) (t s : ℕ) (x : V) :
    cappedWait P S (t+s) x ≤ (s : ℝ) + ∑ y, distribution P s x y * cappedWait P S t y := by
  induction s generalizing t with
  | zero => simp [distribution]
  | succ s ih =>
    rw [show t + (s+1) = t+1+s by omega]
    refine (ih (t+1)).trans ?_
    have h := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_left
      (cap_one p S t y) (dist_pos p s x y)
    simp only [mul_add,mul_one,sum_add_distrib,mass_one p,walk_action] at h
    rw [Nat.cast_succ,add_assoc]
    exact add_le_add le_rfl h

end FixedTierMixing.Proof
