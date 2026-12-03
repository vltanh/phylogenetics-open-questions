module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace ComponentApprox

/-- The cut-crossing count of a walk or terminal order. -/
def crossings {V : Type*} (inClass : V → Bool) (walk : List V) : ℕ :=
  (walk.zipWith (fun u v => if inClass u = inClass v then 0 else 1) walk.tail).sum

noncomputable section

/-- The two varying factors when both exchanged edges lie in a state cut. -/
def swapFactor (a x y z : ℝ) : ℝ :=
  (1 + (a - 1) * (x + z)) * (1 + (a - 1) * (y - z))

/-- Exponential potential for a family of state cuts. -/
def potential {State Edge : Type*} [Fintype State]
    (cut : State → Finset Edge) (a : State → ℝ) (threshold : State → ℕ)
    (x : Edge → ℝ) : ℝ :=
  ∑ s, (∏ e ∈ cut s, (1 + (a s - 1) * x e)) / (a s) ^ threshold s

end
end ComponentApprox
