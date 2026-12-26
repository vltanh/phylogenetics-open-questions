module
public import RandomClippedNJ.Class
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem nearbyWins {X : Type} [Fintype X] (d : X → X → ℝ)
    (i j k l : X) (ε : ℝ) (hn : 3 ≤ Fintype.card X)
    (hi : averageRow d k - averageRow d i ≤ ε)
    (hj : averageRow d l - averageRow d j ≤ ε)
    (hgap : (2 * ε * Fintype.card X) / ((Fintype.card X : ℝ) - 2) <
      d k l - d i j) :
    score d i j < score d k l := by
  have size : 3 ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
  have np : 0 < (Fintype.card X : ℝ) := by linarith
  have den : 0 < (Fintype.card X : ℝ) - 2 := by linarith
  unfold averageRow at hi hj
  rw [← sub_div, div_le_iff₀ np] at hi hj
  rw [div_lt_iff₀ den] at hgap
  unfold score
  refine lt_of_mul_lt_mul_right ?_ den.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ den.ne',div_mul_cancel₀ _ den.ne']
  linarith only [hi,hj,hgap]

theorem noCherryMinimizer {X : Type} [Fintype X] (d : X → X → ℝ)
    (cherry : X → X → Prop) («λ₀» ε : ℝ) (hn : 6 ≤ Fintype.card X)
    («hλ» : 0 < «λ₀») (herr : ε ≤ «λ₀»/8)
    (htrue : ∀ k l, cherry k l → 6 * «λ₀» - «λ₀» / 4 ≤ d k l)
    (hnear : ∀ k l, cherry k l → ∃ i j, i ≠ j ∧ d i j ≤ 5 * «λ₀» + «λ₀» / 4 ∧
       averageRow d k - averageRow d i ≤ ε ∧ averageRow d l - averageRow d j ≤ ε)
    (k l : X) (hmin : ∀ i j, i ≠ j → score d k l ≤ score d i j) :
    ¬ cherry k l := by
  intro hkl
  obtain ⟨i,j,ne,short,hi,hj⟩ := hnear k l hkl
  refine (not_lt_of_ge (hmin i j ne)) (nearbyWins d i j k l ε (by omega) hi hj ?_)
  have size : 6 ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
  have den : 0 < (Fintype.card X : ℝ) - 2 := by linarith
  have gap : «λ₀» / 2 ≤ d k l - d i j := by linarith only [htrue k l hkl,short]
  rw [div_lt_iff₀ den]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right gap den.le)
  linarith only [«hλ»,mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (Fintype.card X)),
    mul_le_mul_of_nonneg_left size «hλ».le]

theorem localRowGap {X : Type} [Fintype X] [Nonempty X] (d D : X → X → ℝ)
    (i k : X) (u A R P Q : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ A) (hr : 0 ≤ R)
    (close shell : Finset X)
    (hclose : (close.card : ℝ) ≤ P) (hshell : (shell.card : ℝ) ≤ Q)
    (h : ∀ l, D k l - D i l ≤ u + (if l ∈ close then A else 0) +
      (if l ∈ shell then R else 0))
    (hi : |averageRow d i - averageRow D i| ≤ u)
    (hk : |averageRow d k - averageRow D k| ≤ u) :
    averageRow d k - averageRow d i ≤ 3*u + (P*A + Q*R) / Fintype.card X := by
  let _ := hu
  have np : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have baseline : averageRow D k - averageRow D i ≤
      u + (P*A + Q*R) / Fintype.card X := by
    have total := sum_le_sum (s := univ) (fun l _ => h l)
    rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul] at total
    simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at total
    unfold averageRow
    rw [← sub_div, div_le_iff₀ np, add_mul, div_mul_cancel₀ _ np.ne']
    linarith only [total,mul_le_mul_of_nonneg_right hclose ha,
      mul_le_mul_of_nonneg_right hshell hr]
  linarith only [baseline,(abs_le.mp hi).1,(abs_le.mp hk).2]

end RandomClippedNJ
