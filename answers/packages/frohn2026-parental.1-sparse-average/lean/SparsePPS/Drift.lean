module

public import SparsePPS.Survival

open scoped Classical Topology

@[expose] public noncomputable section

namespace SparsePPS

open Finset

namespace BirthDeath

variable {j m n H : ℕ}

def base : ℚ := 17/16

def living (x : Fin j → ℕ) := ∑ i, base ^ x i

def potential (x : Fin j → ℕ) := living x / ((j : ℚ) * (j+3))

lemma base_pos : 0 < base := by norm_num [base]

lemma alive_nonneg (x : Fin j → ℕ) : 0 ≤ living x :=
  sum_nonneg fun _ _ => pow_nonneg base_pos.le _

lemma pot_nonneg (x : Fin j → ℕ) : 0 ≤ potential x :=
  div_nonneg (alive_nonneg x) (by positivity)

lemma kill (x : Fin (j+1) → ℕ) (i : Fin (j+1)) :
    living (killTip x i) = living x - base ^ x i := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (Fin.sum_univ_succAbove (fun v => base ^ x v) i).symm

lemma birth (x : Fin (j+1) → ℕ) (i : Fin (j+1)) :
    living (splitTip x i) = living x + 9/8 * base ^ x i := by
  have h : living (splitTip x i) = base^(x i+1) + (base^(x i+1) + living (killTip x i)) := by
    unfold living
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := j)]
    simp only [splitTip, killTip, Fin.cons_zero, Fin.cons_succ]
  rw [h, kill, pow_succ]
  unfold base
  ring

lemma decrease_formula (j : ℕ) (s : ℚ) (hs : 0 ≤ s) :
    (2 * (((j+1 : ℚ)*s + 9/8*s) / ((j+2 : ℚ)*(j+2+3))) +
      (((j+1 : ℚ)*s-s) / ((j : ℚ)*(j+3)))) / (3*(j+1 : ℚ)) ≤ s / ((j+1 : ℚ)*(j+1+3)) := by
  cases j with
  | zero => norm_num; linarith
  | succ j =>
    push_cast
    field_simp
    nlinarith [show 0 ≤ (j : ℚ)*s by positivity, show 0 ≤ (j : ℚ)^2*s by positivity]

lemma decrease (x : Fin (j+1) → ℕ) :
    event (fun i => potential (splitTip x i)) (fun i => potential (killTip x i)) ≤
      potential x := by
  unfold event potential
  rw [sum_add_distrib, ← mul_sum, ← sum_div, ← sum_div]
  simp only [birth, kill, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact decrease_formula j (living x) (alive_nonneg x)

def reward (H : ℕ) := base^H

lemma growth (x : Fin (j+1) → ℕ) (h : j+1 ≤ n) :
    event (fun i => reward (max H (x i+1))) (fun _ => reward H) ≤
      reward H + (n : ℚ)*(n+3) * potential x := by
  have hstep (i : Fin (j+1)) : reward (max H (x i+1)) ≤ reward H + base * base^(x i) := by
    unfold reward
    have h1 := pow_nonneg base_pos.le H
    have h2 := pow_nonneg base_pos.le (x i)
    rcases le_total H (x i+1) with hl|hl
    · rw [max_eq_right hl, pow_succ, mul_comm]
      linarith
    rw [max_eq_left hl]
    exact le_add_of_nonneg_right (mul_nonneg base_pos.le h2)
  have hb : 0 ≤ living x := alive_nonneg x
  have hp : 0 ≤ potential x := pot_nonneg x
  have hj : (j+1 : ℚ) ≤ n := by exact_mod_cast h
  refine (event_mono hstep (fun _ => le_refl (reward H))).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul hj (add_le_add_left hj 3) (by positivity) (by positivity)) hp))
  unfold event potential
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change (2*((j+1 : ℚ)*reward H + base * living x) + (j+1 : ℚ)*reward H) / _ ≤ _
  field_simp
  unfold base
  linarith [show 0 ≤ (j : ℚ)*living x by positivity]

end BirthDeath
end SparsePPS
