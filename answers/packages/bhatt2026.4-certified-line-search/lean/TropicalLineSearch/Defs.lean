import Mathlib

/-! Definitions duplicated verbatim in the independent Palomar Challenge. -/
namespace TropicalLineSearch

noncomputable def profile (C P Q : ℝ) : ℝ := C - P ^ 2 / Q

def quadratic (A B C t : ℝ) : ℝ := A * t ^ 2 + B * t + C

noncomputable def ratio (a b c d e t : ℝ) : ℝ := (a * t + b) ^ 2 / (c * t ^ 2 + 2 * d * t + e)

def candidate (a b c d e l r t : ℝ) : Prop :=
  t = l ∨ t = r ∨
    (a * d - b * c ≠ 0 ∧ t = (b * d - a * e) / (a * d - b * c))

def rawCoord (u v t : ℝ) : ℝ := max (u + t) v

def normalizedCoord (u v t : ℝ) : ℝ := max (u + t) v - max 0 t

def affineCoord (u v : ℝ) (active normalized : Bool) (t : ℝ) : ℝ :=
  ((if active then 1 else 0) - (if normalized then 1 else 0)) * t +
    (if active then u else v)

def ThreePoint {α : Type*} (u : α → α → ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → u i j ≤ max (u i k) (u j k)

def weightedLoss {ι : Type*} (s : Finset ι) (w y z : ι → ℝ) (scale : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (y i - scale * z i) ^ 2

def dot {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * x i * y i

end TropicalLineSearch
