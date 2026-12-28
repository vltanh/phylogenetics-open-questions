module
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace NJBoundary

/-- The NJ criterion, with the two row sums supplied explicitly. -/
def qValue (m d ra rb : ℝ) : ℝ := (m-2)*d-ra-rb

/-- A cherry choice contains the actual stage's pulled-back linear
    comparisons, represented abstractly by their evaluations. -/
structure Choice (V : Type*) where
  compatible : Bool
  rows : List (V → ℝ)

def legal {V : Type*} (x : V) : List (Choice V) → Prop
  | [] => True
  | c :: t => (∀ h ∈ c.rows, 0 ≤ h x) ∧ legal x t

def hasBad {V : Type*} : List (Choice V) → Prop
  | [] => False
  | c :: t => c.compatible = false ∨ hasBad t

def firstBad {V : Type*} : List (Choice V) → List (Choice V)
  | [] => []
  | c :: t => if c.compatible then c :: firstBad t else [c]

def squaredNorm {I : Type*} [Fintype I] (v : I → ℝ) : ℝ :=
  ∑ i, (v i)^2

/-- Squared normal length from the fixed orthogonal component, the total
    free-block length, and the total of the collapsed free components. -/
def normAt (c v collapsed : ℝ) : ℝ := c+v-(3/4)*collapsed

end NJBoundary
-- END SHARED DEFINITIONS
