import Mathlib

/-!
Assignment coordinates for finite Stiefel tropical regression.

All conventions are max-plus.  `CircuitCondition` is the maximal-minor
circuit condition expanded into assignments: on any r+1 columns, a maximum
assignment omitting one column has a tied maximum which uses that column.
No valuated-matroid or LP-duality assumption is built into this definition.
-/

namespace StiefelRegression

open Finset

variable {R C I : Type*} [Fintype R] [Fintype C] [Fintype I]

abbrev Matching (R C : Type*) := R ↪ C

def weight (w : R → C → ℝ) (f : Matching R C) : ℝ :=
  ∑ i, w i (f i)

def Uses (f : Matching R C) (j : C) : Prop := ∃ i, f i = j

def Within (f g : Matching R C) (j : C) : Prop :=
  ∀ i, g i = j ∨ Uses f (g i)

def IsMaximum (w : R → C → ℝ) (f : Matching R C) : Prop :=
  ∀ g, weight w g ≤ weight w f

def LocalMaximum (w : R → C → ℝ) (f : Matching R C) (j : C) : Prop :=
  ∀ g, Within f g j → weight w g ≤ weight w f

def CircuitCondition (w : R → C → ℝ) : Prop :=
  ∀ f j, ¬ Uses f j → LocalMaximum w f j →
    ∃ g, Within f g j ∧ Uses g j ∧ weight w f ≤ weight w g

def LoopFree (w : R → C → ℝ) : Prop :=
  ∀ j, ∃ f, Uses f j ∧ IsMaximum w f

def shifted (A : R → C → ℝ) (y : C → ℝ) : R → C → ℝ :=
  fun i j => A i j - y j

def InStiefel (A : R → C → ℝ) (y : C → ℝ) : Prop :=
  CircuitCondition (shifted A y)

/-- A coordinate-only epigraph for the tropical distance. -/
def LossBound (x y : C → ℝ) (t : ℝ) : Prop :=
  ∀ j k, x j - y j - x k + y k ≤ t

noncomputable def tropicalDistance [Nonempty C] (x y : C → ℝ) : ℝ :=
  (Finset.univ : Finset (C × C)).sup' Finset.univ_nonempty
    (fun p => x p.1 - y p.1 - x p.2 + y p.2)

def DistanceRegression [Nonempty C] (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ),
    (∀ i, InStiefel A (y i)) ∧ (∑ i, tropicalDistance (x i) (y i)) ≤ q

def RegressionFeasible (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ) (t : I → ℝ),
    (∀ i, InStiefel A (y i)) ∧ (∀ i, LossBound (x i) (y i) (t i)) ∧
      (∑ i, t i) ≤ q

/-- Once the embeddings F are fixed, every displayed condition is linear. -/
def BranchFeasible (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (F : I → C → Matching R C) (A : R → C → ℝ)
      (y : I → C → ℝ) (t : I → ℝ),
    (∀ i j, Uses (F i j) j) ∧
    (∀ i j g, weight (shifted A (y i)) g ≤ weight (shifted A (y i)) (F i j)) ∧
    (∀ i, LossBound (x i) (y i) (t i)) ∧ (∑ i, t i) ≤ q

def DualValue (a : R → ℝ) (b : C → ℝ) : ℝ := (∑ i, a i) + ∑ j, b j

def DualFeasible (w : R → C → ℝ) (a : R → ℝ) (b : C → ℝ) : Prop :=
  (∀ j, 0 ≤ b j) ∧ ∀ i j, w i j ≤ a i + b j

/-- The standard finite rectangular-assignment strong-duality statement.
It is an explicit background hypothesis, not an axiom declaration. -/
def AssignmentDuality (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (f : Matching R C),
    DualFeasible w a b ∧ weight w f = DualValue a b

def DualCertificate (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (F : C → Matching R C),
    DualFeasible w a b ∧ (∀ j, Uses (F j) j) ∧
      ∀ j, weight w (F j) = DualValue a b

/-- Actual Boolean selectors: one selected column per row, at most one
selected row per column, and the distinguished target column is selected. -/
def Selector (z : R → C → Bool) (target : C) : Prop :=
  (∀ i, ∃! j, z i j = true) ∧
  (∀ j i k, z i j = true → z k j = true → i = k) ∧
    ∃ i, z i target = true

def IndicatorCertificate (w : R → C → ℝ) : Prop :=
  ∃ (a : R → ℝ) (b : C → ℝ) (z : C → R → C → Bool) (s : C → R → ℝ),
    DualFeasible w a b ∧ (∀ j, Selector (z j) j) ∧
      (∀ j i k, z j i k = true → s j i = w i k) ∧
        ∀ j, (∑ i, s j i) = DualValue a b

def IndicatorRegression (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (A : R → C → ℝ) (y : I → C → ℝ) (t : I → ℝ),
    (∀ i, IndicatorCertificate (shifted A (y i))) ∧
      (∀ i, LossBound (x i) (y i) (t i)) ∧ (∑ i, t i) ≤ q

/-- A sparse presentation stores finite entries in `A`; entries outside
`support` represent minus infinity, regardless of their stored placeholder. -/
def Supported (support : R → C → Prop) (f : Matching R C) : Prop :=
  ∀ i, support i (f i)

def SparseMaximum (support : R → C → Prop) (w : R → C → ℝ)
    (f : Matching R C) : Prop :=
  ∀ g, Supported support g → weight w g ≤ weight w f

def SparseLocalMaximum (support : R → C → Prop) (w : R → C → ℝ)
    (f : Matching R C) (j : C) : Prop :=
  ∀ g, Supported support g → Within f g j → weight w g ≤ weight w f

/-- Expanded maximal-minor circuits with unsupported assignments omitted.
Circuits with no supported assignment impose no condition, exactly as an
all-minus-infinity circuit does. Rank validity is supplied separately by
the existence of a supported row-complete matching. -/
def SparseCircuitCondition (support : R → C → Prop) (w : R → C → ℝ) : Prop :=
  ∀ f, Supported support f → ∀ j, ¬ Uses f j →
    SparseLocalMaximum support w f j →
      ∃ g, Supported support g ∧ Within f g j ∧ Uses g j ∧
        weight w f ≤ weight w g

def SparseLoopFree (support : R → C → Prop) (w : R → C → ℝ) : Prop :=
  ∀ j, ∃ f, Supported support f ∧ Uses f j ∧ SparseMaximum support w f

def SparseInStiefel (support : R → C → Prop) (A : R → C → ℝ)
    (y : C → ℝ) : Prop :=
  SparseCircuitCondition support (shifted A y)

noncomputable def completePresentation (support : R → C → Prop)
    (A : R → C → ℝ) (T : ℝ) : R → C → ℝ := by
  classical
  exact fun i j => if support i j then A i j else T

def truncationLevel (R : Type*) [Fintype R] (K B : ℝ) : ℝ :=
  -2 * (Fintype.card R : ℝ) * (K + B) - 1

def matrixBound (A : R → C → ℝ) : ℝ := ∑ i, ∑ j, |A i j|

def pointsBound (y : I → C → ℝ) : ℝ := ∑ i, ∑ j, |y i j|

/-- The full rank-valid extended-presentation problem, with genuine finite
fitted points and the original sum of tropical distances. -/
def SparseDistanceRegression [Nonempty C] (x : I → C → ℝ) (q : ℝ) : Prop :=
  ∃ (support : R → C → Prop) (A : R → C → ℝ) (f₀ : Matching R C)
      (y : I → C → ℝ),
    Supported support f₀ ∧ (∀ i, SparseInStiefel support A (y i)) ∧
      (∑ i, tropicalDistance (x i) (y i)) ≤ q

end StiefelRegression
