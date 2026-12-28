module
public import LinkedNeutrality.Condition
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

theorem iid_law (p : X → ℝ) (hp : prob p) (n : ℕ) :
    prob (fun x : Fin n → X => ∏ j, p (x j)) := by
  constructor
  · intro x
    exact prod_nonneg fun j _ => hp.1 (x j)
  have mass : ∑ x, p x = 1 := hp.2
  rw [total, ← Fintype.prod_sum (κ := fun _ : Fin n => X) (fun _ => p)]
  simp [mass]

private lemma total_combine (w : I → ℝ) (P : I → X → ℝ) :
    total (combine w P) = mean w (fun i => total (P i)) := by
  simp only [total, combine, mean, mul_sum]
  exact sum_comm

theorem mixture_law (w : I → ℝ) (P : I → X → ℝ) (hw : prob w) (hp : ∀ i, prob (P i)) :
    prob (combine w P) := by
  constructor
  · intro x
    exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hp i).1 x)
  rw [total_combine]
  simp only [mean, fun i => (hp i).2, mul_one]
  exact hw.2

theorem forward (w : I → ℝ) (P : I → X → ℝ) (f : X → ℝ) :
    mean (combine w P) f = mean w (fun i => mean (P i) f) := by
  simp only [mean, combine, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem weighted_tail (w : I → ℝ) (P : I → X → ℝ) (D : X → Prop) (f : X → ℝ) :
    mean (cond (combine w P) D) f =
      mean w (fun i => mean (selected (P i) D) f) /
      mean w (fun i => total (selected (P i) D)) := by
  have select : selected (combine w P) D = combine w (fun i => selected (P i) D) := by
    funext x
    by_cases h : D x <;> simp [combine, selected, h]
  rw [conditional_score, select, forward, total_combine]

end LinkedNeutrality
