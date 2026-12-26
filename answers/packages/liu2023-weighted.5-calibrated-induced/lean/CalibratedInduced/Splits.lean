module
public import CalibratedInduced.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CalibratedInduced
open Finset Filter
open scoped Classical

theorem split_deficit_from_orders
    {Order : Type*} [Fintype Order] (p : Order → ℝ) (hp : isLaw p)
    (crossings : Order → ℕ) (n : ℕ)
    (hn : ∀ o, 2 ≤ crossings o ∧ crossings o ≤ n) :
    let score := (∑ o, p o * (crossings o : ℝ)) / 2
    1 ≤ score ∧ score ≤ (n : ℝ)/2 ∧
    ((∀ o, crossings o = 2) → score = 1) ∧
    ((∑ o, if 4 ≤ crossings o then p o else 0) ≥ 1/2 → 3/2 ≤ score) := by
  dsimp only
  have mean (a : ℝ) : ∑ o, p o * a = a := by rw [← sum_mul, hp.2, one_mul]
  have lo : 2 ≤ ∑ o, p o * (crossings o : ℝ) := by
    apply (mean 2).ge.trans
    refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (hp.1 o)
    exact_mod_cast (hn o).1
  have hi : ∑ o, p o * (crossings o : ℝ) ≤ n := by
    apply le_trans _ (mean n).le
    refine sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (hp.1 o)
    exact_mod_cast (hn o).2
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro always
    simp only [always, Nat.cast_ofNat, mean]
    norm_num
  · intro often
    have extra (o : Order) :
        p o * 2 + (if 4 ≤ crossings o then p o else 0) * 2 ≤ p o * (crossings o : ℝ) := by
      split
      · rename_i many
        have bound : (4:ℝ) ≤ crossings o := by exact_mod_cast many
        linarith only [mul_le_mul_of_nonneg_left bound (hp.1 o)]
      · rw [zero_mul, add_zero]
        refine mul_le_mul_of_nonneg_left ?_ (hp.1 o)
        exact_mod_cast (hn o).1
    have bound := sum_le_sum (s := univ) fun o _ => extra o
    rw [sum_add_distrib, mean, ← sum_mul] at bound
    linarith only [bound, often]

theorem population_gap
    {Mask : Type*} [Fintype Mask]
    (reference minLength gap : Mask → ℝ) (changes : Mask → Prop) [DecidablePred changes]
    (href : ∀ s, 0 < reference s) (hmin : ∀ s, 0 < minLength s)
    (hchanged : ∀ s, changes s → minLength s / 2 ≤ gap s)
    (hsame : ∀ s, ¬ changes s → gap s = 0) :
    splitDeficit reference minLength changes ≤ ∑ s, reference s * gap s ∧
    ((∑ s, reference s * gap s) = 0 ↔ ∀ s, ¬ changes s) := by
  have lower : splitDeficit reference minLength changes ≤ ∑ s, reference s * gap s := by
    rw [splitDeficit, sum_div]
    refine sum_le_sum fun s _ => ?_
    split
    · rename_i hs
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hchanged s hs) (href s).le
    · rename_i hs
      rw [hsame s hs, mul_zero, zero_div]
  refine ⟨lower, ?_, ?_⟩
  · intro eq s hs
    have pos : 0 < splitDeficit reference minLength changes := by
      apply div_pos _ (by norm_num)
      refine sum_pos' (fun i _ => ?_) ⟨s,mem_univ _,?_⟩
      · split
        · exact (mul_pos (href _) (hmin _)).le
        · exact le_rfl
      · rw [ite_eq_left hs]
        exact mul_pos (href s) (hmin s)
    exact (pos.trans_le lower).ne eq.symm
  · intro no
    exact sum_eq_zero fun s _ => by rw [hsame s (no s), mul_zero]

end CalibratedInduced
