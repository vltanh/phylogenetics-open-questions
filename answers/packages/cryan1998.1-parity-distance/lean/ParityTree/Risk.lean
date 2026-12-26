module
public import ParityTree.Defs
@[expose] public noncomputable section
namespace ParityTree
open Finset

theorem chain_output (s : Bool × Bool) (steps : List (Bool × Bool)) :
    chain s steps = (steps.map Prod.snd,s.2 ^^ parity steps) := by
  induction steps generalizing s with
  | nil => simp [chain,parity]
  | cons b steps ih =>
    simp [chain,ih,advance,parity]

theorem predictor {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a : ℝ) (q : α × Bool → ℝ) :
    (1-2*a) * mistakes p f (chooseLabel q) ≤ error (noiseMass f p a) q := by
  unfold mistakes error
  rw [mul_sum,Fintype.sum_prod_type]
  refine sum_le_sum ?_
  intro x _
  rw [Fintype.sum_bool]
  split
  · rw [mul_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  rename_i g
  cases h : f x
  · have t : q (x,false) < q (x,true) := by simpa [chooseLabel,h] using g
    simp [noiseMass,h]
    linarith [neg_le_abs (p x * a - q (x,true)),le_abs_self (p x * (1-a) - q (x,false))]
  · have t : q (x,true) ≤ q (x,false) := by simpa [chooseLabel,h] using g
    simp [noiseMass,h]
    linarith [le_abs_self (p x * (1-a) - q (x,true)),neg_le_abs (p x * a - q (x,false))]

theorem clean_risk {α : Type} [Fintype α] (f : α → Bool) (p : α → ℝ)
    (a ε : ℝ) (h : a < 1/2) (q : α × Bool → ℝ)
    (e : error (noiseMass f p a) q ≤ (1-2*a)*ε) :
    mistakes p f (chooseLabel q) ≤ ε :=
  le_of_mul_le_mul_left ((predictor f p a q).trans e) (by linarith)

end ParityTree
