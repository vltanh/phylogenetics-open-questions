import Mathlib

/-!
Definitions for the explicitly conditional arithmetic/analytic results in the paper.
No complexity theorem or graph-reduction theorem is postulated as a Lean axiom.
-/

noncomputable section
open scoped BigOperators

namespace LikelihoodGap

def modifiedThreshold : ℝ := 250 / 249

def ordinaryThreshold : ℝ := 1951 / 1946

def quarticYes (h ε : ℝ) : ℝ := 10 * h + 32 + 2 * ε

def quarticNo (h ε : ℝ) : ℝ := 10 * h + 33 - 2 * ε

def cubicYes (h ε : ℝ) : ℝ := 8 * h + 66 + 2 * ε

def cubicNo (h ε : ℝ) : ℝ := 8 * h + 67 - 2 * ε

/-- An abstract approximation predicate has no feasible fixed ratio below `R`. -/
def HardBelow (approx : ℝ → Prop) (R : ℝ) : Prop :=
  ∀ q : ℝ, 1 < q → q < R → ¬ approx q

/-- The precise logical interface supplied by Roch's published Proposition 1. -/
def ApproxTransfer (source target : ℝ → Prop) : Prop :=
  ∀ q r : ℝ, 1 < q → q < r → target q → source r

def edgeFactor (p : ℝ) (flip : Bool) : ℝ :=
  if flip then p else 1 - p

def smooth (η p : ℝ) : ℝ := (1 - 4 * η) * p + η

/-- A finite latent-state model; zero weights can exclude incompatible assignments. -/
def siteLikelihood {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) (s : Site) : ℝ :=
  ∑ a ∈ assignments, weights s a * ∏ e ∈ edges, edgeFactor (p e) (flips s a e)

def likelihood {Edge Assignment Site : Type*}
    (edges : Finset Edge) (assignments : Finset Assignment) (sites : Finset Site)
    (flips : Site → Assignment → Edge → Bool)
    (weights : Site → Assignment → ℝ) (p : Edge → ℝ) : ℝ :=
  ∏ s ∈ sites, siteLikelihood edges assignments flips weights p s

end LikelihoodGap
