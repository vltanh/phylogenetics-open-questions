module
public import StretchRates.Sharp
public import StretchRates.Cuts
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

theorem scale_cuts (F : ℕ → ℕ → ℝ) (n : ℕ) (g h : List ℝ → ℝ) (c : ℝ)
    (s : ∀ l, (n = 0 ↔ l = []) → g l = h l * c) :
    cuts F g n = cuts F h n * c := by
  induction n using Nat.strong_induction_on generalizing g h with
  | ind n ih =>
    conv_lhs => rw [cuts]
    conv_rhs => lhs; rw [cuts]
    by_cases zero : n = 0
    · simp only [zero,ite_true]
      exact s _ (by simp [zero])
    · simp only [zero,ite_false,sum_mul]
      exact sum_congr rfl fun i _ => ih i i.isLt _ _ fun l _ => s _ (by simp [zero])

theorem marginal_dp (ρ e : ℝ) (F : ℕ → ℕ → ℝ) (V : ℕ → ℝ)
    (init : V 0 = (1-(1-ρ)*e)⁻¹)
    (recurrence : ∀ n, 0 < n → V n =
      ∑ i : Fin n, V i * ((if i.val = 0 then ρ else 1-ρ) * F i n / (1-(1-ρ)*e)))
    (n : ℕ) : V n = cuts F (marginal ρ e) n := by
  have form (l : List ℝ) : marginal ρ e l = tiledScore ρ l / (1-(1-ρ)*e)^(l.length+1) := by
    cases l <;> simp [tiledScore,marginal,visible]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [cuts]
    by_cases hz : n = 0
    · simp [hz,init,marginal]
    rw [ite_eq_right hz,recurrence n (Nat.pos_of_ne_zero hz)]
    refine sum_congr rfl fun i _ => ?_
    rw [ih i i.isLt]
    symm
    apply scale_cuts
    intro l left
    rw [form,form]
    have step := factorization ρ (fun j k (_ : Unit) => F j k) i n () l left
    simp only [factor] at step
    rw [step,List.length_append,List.length_singleton,pow_succ _ (l.length+1)]
    rw [div_mul_div_comm]

end StretchRates
