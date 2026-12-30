module

public import RareLandscape.Polynomial

@[expose] public noncomputable section

open RareLandscape Finset Filter Asymptotics
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [Fintype S] [Fintype V] [DecidableEq V] [DecidableEq S]
variable [Fintype X] [DecidableEq X]

/-- Feasible point with finite logarithms on the first-order support. -/
def Feasible (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (z : Times V) : Prop :=
  NonnegTimes T z ∧ ∀ y ∈ SinglePatterns P, 0 < LeadingPoly T P.pi F.Q z y

/-- Maximizer of the order-ε objective. -/
def Maximizer (P : Truth S X V) (F : Fit S P.pi) (T : Tree X V) (z : Times V) : Prop :=
  Feasible P F T z ∧ ∀ w, Feasible P F T w → CoeffScore P F T w ≤ CoeffScore P F T z

omit [Fintype V] [Fintype X] [DecidableEq X] in
lemma length_nonneg (T : Tree X V) (z : Times V) (hz : NonnegTimes T z) : 0 ≤ Length T z :=
  sum_nonneg hz

end RareLandscapeProof
