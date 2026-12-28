import Mathlib

/-! Definitions only. Rows are coefficients of linear diversity indices. -/
namespace ReverseIndices
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]

def mass (A : Finset X) (g : X → ℝ) : ℝ := ∑ x ∈ A, g x

def Complete (g : X → ℝ) : Prop := (∑ x, g x) = 1

def Supported (A : Finset X) (g : X → ℝ) : Prop := ∀ x, x ∉ A → g x = 0

def LocalRow (A : Finset X) (g : X → ℝ) : Prop := Complete g ∧ Supported A g

def Probability (g : X → ℝ) : Prop := Complete g ∧ ∀ x, 0 ≤ g x

def LocalProbability (A : Finset X) (g : X → ℝ) : Prop :=
  LocalRow A g ∧ ∀ x, 0 ≤ g x

def mix (p : ℝ) (h k : X → ℝ) (x : X) : ℝ := p * h x + (1 - p) * k x

def uniformRow (A : Finset X) (x : X) : ℝ :=
  if x ∈ A then 1 / (A.card : ℝ) else 0

def pointRow (a : X) (x : X) : ℝ := if x = a then 1 else 0

def normalizedRow (A : Finset X) (g : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then g x / mass A g else 0

/-- Uniform choice in the exactly characterized zero-mass fiber. -/
def reverseRow (A : Finset X) (g : X → ℝ) : X → ℝ :=
  if mass A g = 0 then uniformRow A else normalizedRow A g

/-- The full cluster has no proper associated split, so its row is a stated convention. -/
def clusterRow (C : Finset X) (g : X → ℝ) : X → ℝ :=
  if C = Finset.univ then uniformRow C else reverseRow C g

/-- A complete supported row for every signed input, including singular side masses.
It is an affine correction, not an asserted inverse of a fixed half-lift. -/
def affineRow (A : Finset X) (g : X → ℝ) (x : X) : ℝ :=
  if x ∈ A then 2 * g x + (1 - 2 * mass A g) / (A.card : ℝ) else 0

def score {I : Type*} [Fintype I] (K : I → X → ℝ) (w : I → ℝ) (x : X) : ℝ :=
  ∑ i, w i * K i x

def fpSplitRow (A : Finset X) : X → ℝ :=
  mix (1 / 2) (uniformRow A) (uniformRow Aᶜ)

def shapleySplitRow (A : Finset X) : X → ℝ :=
  mix ((Aᶜ.card : ℝ) / Fintype.card X) (uniformRow A) (uniformRow Aᶜ)

/-- Literal separation of the two endpoints of an unordered pair coordinate. -/
def cutCoeff {E : Type*} (u v : E → X) (A : Finset X) (e : E) : ℝ :=
  if (u e ∈ A ∧ v e ∉ A) ∨ (v e ∈ A ∧ u e ∉ A) then 1 else 0

def cutValue {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : ℝ := ∑ e, cutCoeff u v A e * t e

def pauplinRow {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) (x : X) : ℝ :=
  (∑ e, if u e = x ∨ v e = x then cutCoeff u v A e * t e else 0) / 2

def cutMatrix {S E : Type*} (u v : E → X) (A : S → Finset X) : Matrix S E ℝ :=
  fun s e => cutCoeff u v (A s) e

/-- The published nested sum; no independent index is substituted. -/
def sourcePauplin {S E : Type*} [Fintype S] [Fintype E]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ) (s : S) (x : X) : ℝ :=
  (∑ e, if u e = x ∨ v e = x then ∑ j, cutMatrix u v A s e * R e j else 0) / 2

end
end ReverseIndices
