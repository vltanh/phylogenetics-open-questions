import BayesPath.Core
import Mathlib.Data.Real.Basic

namespace BayesPath

/-- Each of the three A trees has mass q/3; each B tree has mass (1-q)/3. -/
noncomputable def risk (q : Real) (T : Tree) : Real :=
  (q * costA T + (1 - q) * costB T) / 3

/-- Global Bayes minimization, allowing ties. -/
def IsBayes (q : Real) (T : Tree) : Prop :=
  Valid T ∧ ∀ U : Tree, Valid U → risk q T ≤ risk q U

/-- Unique global minimization over every (possibly unresolved) six-taxon topology. -/
def UniqueBayes (q : Real) (T : Tree) : Prop :=
  Valid T ∧ ∀ U : Tree, Valid U → U ≠ T → risk q T < risk q U

end BayesPath
