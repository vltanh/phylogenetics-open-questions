module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace TourWeights
open scoped BigOperators

def load {P E : Type*} [Fintype P] [DecidableEq E] (path : P → Finset E) (x : P → ℝ) (e : E) :=
  ∑ p, if e ∈ path p then x p else 0

def distance {P E : Type*} (path : P → Finset E) (y : E → ℝ) (p : P) :=
  ∑ e ∈ path p, y e

def objective {P : Type*} [Fintype P] [DecidableEq P] (U : ℝ) (c x : P → ℝ) (q : P) :=
  (U - ∑ p ∈ Finset.univ.erase q, c p*x p)/x q

def offTour {P : Type*} (U : ℝ) (d : Finset P) (c : P → ℝ) := 2*U-∑ p ∈ d,c p

/-- Ordered arcs in the bipartite double cover. Fillers have already been removed. -/
def rounded {V : Type*} (flow : V → V → ℝ) (i j : V) := (flow i j + flow j i)/4

end TourWeights
-- END SHARED DEFINITIONS
