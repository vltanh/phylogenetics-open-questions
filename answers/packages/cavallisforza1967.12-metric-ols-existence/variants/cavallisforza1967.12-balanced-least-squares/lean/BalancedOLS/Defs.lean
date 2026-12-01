import Mathlib

open scoped BigOperators

namespace BalancedOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared loss. -/
def loss (d x : E) : ℝ := ‖d - x‖ ^ 2

/-- The positive direction is feasible on a nontrivial interval. -/
def FeasibleDir (C : Set E) (x v : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • v ∈ C

/-- Finite cut-direction formulation of balanced refinement (Section 2). -/
def Balanced {ι : Type*} (C : Set E) (x : E) (v : ι → E)
    (I J : Finset ι) : Prop :=
  (∀ i ∈ I, FeasibleDir C x (v i) ∧ FeasibleDir C x (-v i)) ∧
  (∀ j ∈ J, j ∈ I ∨ ∃ S : Finset ι, j ∈ S ∧
    (∀ s ∈ S, FeasibleDir C x (v s)) ∧
    ∃ a : ι → ℝ, (∑ s ∈ S, v s) = ∑ i ∈ I, a i • v i)

def Minimizer (C : Set E) (d x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, loss d x ≤ loss d y

end BalancedOLS
