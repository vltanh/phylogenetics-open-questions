module
public import RandomTreeDistance.Weighted
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

def avg {X : Type} [Fintype X] (p f : X → ℝ) := ∑ x, p x * f x

def iid {X : Type} (p : X → ℝ) (k : ℕ) (ω : Fin k → X) := ∏ i, p (ω i)

def law {X : Type} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

section
variable {X : Type} [Fintype X] {p : X → ℝ}

lemma avg_prod (p f : X → ℝ) (k : ℕ) :
    avg (iid p k) (fun ω => ∏ i, f (ω i)) = (avg p f)^k := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => X) (fun _ x => p x * f x)
  simp only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] at h
  exact h.symm

lemma law.iid_law (hp : law p) (k : ℕ) : law (iid p k) := by
  refine ⟨fun ω => prod_nonneg (fun _ _ => hp.1 _), ?_⟩
  have h := Fintype.prod_sum (κ := fun _ : Fin k => X) (fun _ x => p x)
  simp only [hp.2, prod_const_one] at h
  exact h.symm

lemma law.mono (hp : law p) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp.1 _)

lemma law.const (hp : law p) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, hp.2, one_mul]

lemma avg_add (p f g : X → ℝ) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub (p f g : X → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (p : X → ℝ) (c : ℝ) (f : X → ℝ) :
    avg p (fun x => c * f x) = c * avg p f := by
  simp only [avg, mul_sum, mul_left_comm c]

lemma avg_sum {I : Type} [Fintype I] (p : X → ℝ) (f : X → I → ℝ) :
    avg p (fun x => ∑ i, f x i) = ∑ i, avg p (fun x => f x i) := by
  simp only [avg, mul_sum]
  exact sum_comm

end
end RandomTreeDistance
