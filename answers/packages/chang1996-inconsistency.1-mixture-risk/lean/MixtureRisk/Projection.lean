module
public import MixtureRisk.Zones
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical


theorem project_metric (x x' y y' z z' : ℝ)
    (xy : x+x' ≤ y+y') (xz : x+x' ≤ z+z')
    (a₁ : z' ≤ x+y) (a₂ : y' ≤ x+z)
    (b₁ : y ≤ x+z') (b₂ : z ≤ x+y')
    (c₁ : z ≤ x'+y) (c₂ : y' ≤ x'+z')
    (d₁ : y ≤ x'+z) (d₂ : z' ≤ x'+y') :
    ∃ a b c d e : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      (x-(a+b))^2+(x'-(c+d))^2+(y-(a+c+e))^2+(y'-(b+d+e))^2+
        (z-(a+d+e))^2+(z'-(b+c+e))^2 = (y+y'-(z+z'))^2/4 := by
  refine ⟨(2*x+y+z-z'-y')/4,(2*x+z'+y'-y-z)/4,(2*x'+y+z'-z-y')/4,
    (2*x'+z+y'-y-z')/4,(y+y'+z+z'-2*(x+x'))/4,?_,?_,?_,?_,?_,?_⟩
  all_goals linarith

theorem contrast_bound (a b c d : ℝ) :
    (a+b-(c+d))^2/4 ≤ a^2+b^2+c^2+d^2 := by
  linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b+c+d)]

theorem residual_gap (x x' y y' z z' X X' Y Y' Z Z' : ℝ)
    (xy : x+x' < y+y') (xz : x+x' < z+z')
    (other : Y+Y' ≤ X+X' ∧ X+X' = Z+Z') :
    (y+y'-(z+z'))^2/4 <
      (x-X)^2+(x'-X')^2+(y-Y)^2+(y'-Y')^2+(z-Z)^2+(z'-Z')^2 := by
  rcases le_total (z+z') (y+y') with h | h
  · have h₁ : y+y'-(z+z') < (y-Y)+(y'-Y')-((x-X)+(x'-X')) := by linarith
    have h₂ := pow_lt_pow_left₀ h₁ (sub_nonneg.mpr h) (show 2 ≠ 0 by decide)
    linarith only [h₂,contrast_bound (y-Y) (y'-Y') (x-X) (x'-X'),sq_nonneg (z-Z),
      sq_nonneg (z'-Z')]
  · have h₁ : z+z'-(y+y') < (z-Z)+(z'-Z')-((x-X)+(x'-X')) := by linarith
    have h₂ := pow_lt_pow_left₀ h₁ (sub_nonneg.mpr h) (show 2 ≠ 0 by decide)
    nlinarith only [h₂,contrast_bound (z-Z) (z'-Z') (x-X) (x'-X'),sq_nonneg (y-Y),
      sq_nonneg (y'-Y')]

end MixtureRisk
