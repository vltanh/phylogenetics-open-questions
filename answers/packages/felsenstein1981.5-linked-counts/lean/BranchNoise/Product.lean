module
public import BranchNoise.Defs
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

variable {A : Type} [Fintype A] (p : A → ℝ) (s x : ℝ)

theorem left (n : ℕ) (f g h : List A → ℝ) (r : ℝ) :
    pair p s x n (fun l => f l + r * g l) h =
      pair p s x n f h + r * pair p s x n g h := by
  induction n generalizing f g h with
  | zero => simp only [pair]; ring
  | succ n ih =>
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [ih, orient]
    ring

theorem right (n : ℕ) (f g h : List A → ℝ) (r : ℝ) :
    pair p s x n h (fun l => f l + r * g l) =
      pair p s x n h f + r * pair p s x n h g := by
  induction n generalizing f g h with
  | zero => simp only [pair]; ring
  | succ n ih =>
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [ih, orient]
    ring

theorem split (n : ℕ) (f g : List A → ℝ) :
    orient ((1+exp (-s*x))/2) (pair p s x n f f) (pair p s x n g g)
      (pair p s x n f g) (pair p s x n g f) =
    (pair p s x n (fun l => f l + 1*g l) (fun l => f l + 1*g l) +
    exp (-s*x) * pair p s x n (fun l => f l + (-1)*g l) (fun l => f l + (-1)*g l))/4 := by
  simp only [orient, left, right]
  ring

theorem tilt {f : ℝ → ℝ} (hf : Spectrum f) (c b : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    Spectrum (fun x => c * exp (-b*x) * f x) := by
  induction hf with
  | @basic a d ha hd =>
    convert Spectrum.basic (mul_nonneg hc ha) (add_nonneg hb hd) using 1
    funext y
    rw [show -(b+d)*y = -b*y + -d*y by ring, exp_add]
    ring
  | plus _ _ i j =>
    simp only [mul_add]
    exact i.plus j

theorem total {F : A → ℝ → ℝ} (h : ∀ i, Spectrum (F i)) :
    Spectrum (fun y => ∑ i, F i y) := by
  suffices H : ∀ u : Finset A, Spectrum (fun y => ∑ i ∈ u, F i y) from H univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using (Spectrum.basic (le_refl (0:ℝ)) (le_refl (0:ℝ)))
  | @insert i u hi ih =>
    simp only [sum_insert hi]
    exact (h i).plus ih

theorem spectrum (hp : ∀ i, 0 ≤ p i) (hs : 0 ≤ s) (n : ℕ) (f : List A → ℝ) :
    Spectrum (fun y => pair p s y n f f) := by
  induction n generalizing f with
  | zero =>
    simpa [pair, sq] using Spectrum.basic (sq_nonneg (f [])) (le_refl (0:ℝ))
  | succ n ih =>
    simp only [pair]
    apply total
    intro i
    apply total
    intro j
    simp only [split]
    have m := ih (fun l => f (i::l) + 1*f (j::l))
    have d := ih (fun l => f (i::l) + (-1)*f (j::l))
    have w : 0 ≤ p i * p j / 4 := by have := hp i; have := hp j; positivity
    convert tilt (m.plus (tilt d 1 s (by norm_num) hs)) (p i * p j / 4) 0 w le_rfl using 1
    funext y
    simp only [neg_zero, zero_mul, exp_zero]
    ring

end BranchNoise
