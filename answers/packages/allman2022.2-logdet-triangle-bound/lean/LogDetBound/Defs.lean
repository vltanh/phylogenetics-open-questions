module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Finite probability laws for an arbitrarily replicable sister group. -/

@[expose] public section
namespace LogDetBound

open Matrix
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

/-- A complete observed site with `n` sister states and one outgroup state. -/
abbrev Site (ι : Type*) (n : ℕ) := (Fin n → ι) × ι

def expect {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ ω, w ω * f ω

def bilinear (A : Mat ι) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ y)

/-- The displayed moments are expectations under an actual finite probability law.
`A` is the pattern matrix of two distinct sisters, `B` the sister and outgroup
matrix, and `D` the common one-state second-moment matrix. -/
structure ReplicateLaw (A B D : Mat ι) (n : ℕ) where
  weight : Site ι n → ℝ
  nonnegative : ∀ ω, 0 ≤ weight ω
  mass : ∑ ω, weight ω = 1
  within : ∀ (i j : Fin n) (x y : ι → ℝ),
    expect weight (fun ω => x (ω.1 i) * y (ω.1 j)) =
      if i = j then bilinear D x y else bilinear A x y
  cross : ∀ (i : Fin n) (x y : ι → ℝ),
    expect weight (fun ω => x (ω.1 i) * y ω.2) = bilinear B x y
  outside : ∀ (x y : ι → ℝ),
    expect weight (fun ω => x ω.2 * y ω.2) = bilinear D x y

/-- Every finite number of sisters can be sampled without changing pairwise
patterns. -/
def Replicable (A B D : Mat ι) : Prop :=
  ∀ n : ℕ, 0 < n → Nonempty (ReplicateLaw A B D n)

def replicateScore (n : ℕ) (x y : ι → ℝ) (ω : Site ι n) : ℝ :=
  (∑ i : Fin n, x (ω.1 i)) + (n : ℝ) * y ω.2

def blockForm (A B D : Mat ι) (x y : ι → ℝ) : ℝ :=
  bilinear A x x + 2 * bilinear B x y + bilinear D y y

end
end LogDetBound
