module
public import BranchNoise.Grid
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

theorem determinant (x : ℝ) (hx : 0 ≤ x) : 0 < D x := by
  unfold D
  positivity

theorem firstStep (x u v w : ℝ) (hx : 0 ≤ x) :
    moments x u v w ↔ u-1 = 4/D x ∧ v-1 = 6/D x ∧ w-1 = equilibrium x := by
  have hd := (determinant x hx).ne'
  unfold moments equilibrium
  simp only [eq_div_iff hd]
  unfold D
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination (3+5*x/2+x^2/2)*a + 4*(1+x)*b + 4*c
    · linear_combination x/2*(1+x)*a + 6*(1+x)*b + 6*c
    · linear_combination x^2/2*a + 6*x*b + (18+x)*c
  rintro ⟨a,b,c⟩
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ hd
    unfold D
    linear_combination 6*a - 4*b
  · apply mul_right_cancel₀ hd
    unfold D
    linear_combination -x/2*a + (3+x/2)*b - c
  · apply mul_right_cancel₀ hd
    unfold D
    linear_combination -x*b + (1+x)*c

theorem decreasingRoot : StrictAntiOn equilibrium (Set.Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  apply (div_lt_div_iff₀ (determinant y hy) (determinant x hx)).mpr
  have a : 0 < (y-x)*(x*y+18*x+18*y+216) := by have := sub_pos.mpr h; positivity
  unfold D
  linarith only [a]

theorem rootValues : equilibrium 0 = 1 ∧ equilibrium 2 = 5/12 ∧
    ∀ x : ℝ, 0 ≤ x → (equilibrium x = 1/2 ↔ x = (√193-11)/2) := by
  refine ⟨by norm_num [equilibrium,D],by norm_num [equilibrium,D],?_⟩
  intro x hx
  unfold equilibrium
  rw [div_eq_iff (determinant x hx).ne']
  unfold D
  have a := Real.sq_sqrt (show (0:ℝ) ≤ 193 by norm_num)
  constructor
  · intro b
    have e : (2*x+11)^2 = (√193)^2 := by linarith
    have h := (sq_eq_sq₀ (by positivity : 0 ≤ 2*x+11) (sqrt_nonneg _)).mp e
    linarith
  intro b
  rw [b]
  nlinarith only [a]

theorem ancestral (x a u v w : ℝ) (hx : 0 ≤ x) (sys : moments x u v w) :
    (1-a)^2*u + 2*a*(1-a)*v + a^2*w - 1 = mix x a := by
  obtain ⟨e,f,g⟩ := (firstStep x u v w hx).mp sys
  unfold equilibrium at g
  have hd := (determinant x hx).ne'
  rw [eq_div_iff hd] at e f g
  unfold mix
  rw [eq_div_iff hd]
  linear_combination (1-a)^2*e + 2*a*(1-a)*f + a^2*g

end BranchNoise
