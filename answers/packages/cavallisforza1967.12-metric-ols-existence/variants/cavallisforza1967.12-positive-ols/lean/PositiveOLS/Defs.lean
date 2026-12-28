import Mathlib

open scoped BigOperators
namespace PositiveOLS
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector can be followed a positive distance inside the feasible set. -/
def LocalRay (C : Set E) (x v : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • v ∈ C

/-- A finite sequence, with repetitions allowed, of local rays summing to zero. -/
def Balanced (C : Set E) (x v : E) : Prop :=
  ∃ (m : ℕ) (w : Fin (m+1) → E),
    w 0 = v ∧ (∀ i, LocalRay C x (w i)) ∧ ∑ i, w i = 0

def Nearest (C : Set E) (d x : E) : Prop :=
  x ∈ C ∧ ∀ y ∈ C, ‖d - x‖ ≤ ‖d - y‖

end PositiveOLS
