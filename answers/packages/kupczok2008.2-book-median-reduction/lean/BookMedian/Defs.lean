import Mathlib

/-! Explicit finite weighted data on a product of a Euclidean spine and a
wedge of Euclidean pages. Normal orthants are treated by nonnegative data.
All formulae use the L² product, never the ordinary product's max norm. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section
open scoped BigOperators InnerProductSpace

namespace BookMedian

variable {E V I K : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Pair (E V : Type*) := WithLp 2 (E × V)

def pair (x : E) (y : V) : Pair E V := WithLp.toLp 2 (x, y)

def pairNorm (x : E) (y : V) : ℝ := ‖pair x y‖

structure Sample (E V I K : Type*) where
  weight : I → ℝ
  spine : I → E
  normal : I → V
  page : I → K

def NonnegativeWeights (D : Sample E V I K) : Prop := ∀ i, 0 ≤ D.weight i

def radius (D : Sample E V I K) (x₀ : E) (i : I) : ℝ :=
  pairNorm (x₀ - D.spine i) (D.normal i)

def distance [DecidableEq K] (D : Sample E V I K) (j : K)
    (x : E) (y : V) (i : I) : ℝ :=
  if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
  else pairNorm (x - D.spine i) (‖y‖ + ‖D.normal i‖)

def loss [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) : ℝ := ∑ i, D.weight i * distance D j x y i

def spineLoss [Fintype I] (D : Sample E V I K) (x : E) : ℝ :=
  ∑ i, D.weight i * radius D x i

def atomMass [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, if radius D x₀ i = 0 then D.weight i else 0

def tangent [Fintype I] (D : Sample E V I K) (x₀ : E) : E :=
  ∑ i, (D.weight i / radius D x₀ i) • (x₀ - D.spine i)

def pageVector [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : V :=
  ∑ i, if D.page i = j then (D.weight i / radius D x₀ i) • D.normal i else 0

def pageMass [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  ∑ i, if D.page i = j then D.weight i / radius D x₀ i * ‖D.normal i‖ else 0

def totalMass [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, D.weight i / radius D x₀ i * ‖D.normal i‖

def outsideMass [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  totalMass D x₀ - pageMass D x₀ j

def slope [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : ℝ :=
  outsideMass D x₀ j - ‖pageVector D x₀ j‖

def curvatureCharge [Fintype I] (D : Sample E V I K) (x₀ : E) : ℝ :=
  ∑ i, D.weight i / (2 * radius D x₀ i)

def linearTerm [DecidableEq K] (D : Sample E V I K) (x₀ : E) (j : K)
    (u : E) (v : V) (i : I) : ℝ :=
  D.weight i / radius D x₀ i * (⟪x₀ - D.spine i, u⟫_ℝ +
    if D.page i = j then -⟪D.normal i, v⟫_ℝ else ‖D.normal i‖ * ‖v‖)

def pageCertificate [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (x₀ : E) (j : K) : Prop :=
  pairNorm (tangent D x₀) (min (slope D x₀ j) 0) ≤ atomMass D x₀

def IsSpineMedian [Fintype I] (D : Sample E V I K) (x₀ : E) : Prop :=
  ∀ x, spineLoss D x₀ ≤ spineLoss D x

def IsMedian [Fintype I] [DecidableEq K]
    (D : Sample E V I K) (j : K) (x : E) (y : V) : Prop :=
  ∀ k u v, loss D j x y ≤ loss D k u v

def coneObjective [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) (r : ℝ) : ℝ :=
  ∑ i, D.weight i * (if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
    else pairNorm (x - D.spine i) (r + ‖D.normal i‖))

def ConeFeasible [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (x : E) (y : V) (r : ℝ) (z : I → ℝ) : Prop :=
  ‖y‖ ≤ r ∧ ∀ i, (if D.page i = j then pairNorm (x - D.spine i) (y - D.normal i)
    else pairNorm (x - D.spine i) (r + ‖D.normal i‖)) ≤ z i

def DualFeasible [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (α : I → E) (β : I → V) (γ : I → ℝ) : Prop :=
  (∀ i, if D.page i = j then pairNorm (α i) (β i) ≤ D.weight i
    else pairNorm (α i) (γ i) ≤ D.weight i) ∧
  (∑ i, α i) = 0 ∧
  ‖∑ i, if D.page i = j then β i else 0‖ ≤ ∑ i, if D.page i = j then 0 else γ i

def dualValue [Fintype I] [DecidableEq K] (D : Sample E V I K)
    (j : K) (α : I → E) (β : I → V) (γ : I → ℝ) : ℝ :=
  ∑ i, (-⟪α i, D.spine i⟫_ℝ +
    (if D.page i = j then -⟪β i, D.normal i⟫_ℝ else γ i * ‖D.normal i‖))

end BookMedian
end
-- END SHARED DEFINITIONS
