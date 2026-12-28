import GaussianSupport.StatementDefs
import GaussianSupport.StatementRobustDefs

noncomputable section
open scoped BigOperators

namespace GaussianSupport

def familyA (q : ℝ) : ℝ := (1 + q) ^ 2
def familyB (q : ℝ) : ℝ := 4 * q
def familyC (q : ℝ) : ℝ := (1 - q) ^ 2
def familyD (q : ℝ) : ℝ := 1 - q ^ 2
def familyParameter (q : ℝ) : ℝ := familyB q / familyA q

/-- The full CFN family as the squared pendant fidelity q varies. -/
def familyProbability (t : Topology) (q x : ℝ) (p : Pattern) : ℝ :=
  let c := (familyA q + familyB q * x) / 16
  let a := (familyA q - familyB q * x) / 16
  let b := familyC q / 16
  let s := familyD q / 16
  ![![c, s, s, a, s, b, b, s, s, b, b, s, a, s, s, c],
    ![c, s, s, b, s, a, b, s, s, b, a, s, b, s, s, c],
    ![c, s, s, b, s, b, a, s, s, a, b, s, b, s, s, c]] t p

def familyDataLikelihood (t : Topology) (q x : ℝ) : ℝ :=
  ∏ p : Pattern, familyProbability t q x p ^ counts p

def familyRawLikelihood (t : Topology) (q x : ℝ) : ℝ :=
  ![(familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 8 * familyC q ^ 8,
    (familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 4 * familyC q ^ 12,
    (familyA q + familyB q * x) ^ 10 * (familyA q - familyB q * x) ^ 4 * familyC q ^ 12] t

def normalizedFamilyLikelihood (t : Topology) (v x : ℝ) : ℝ :=
  ![gKernel 8 v x, (1 - v) ^ 4 * gKernel 4 v x,
    (1 - v) ^ 4 * gKernel 4 v x] t

def familyScale (q : ℝ) : ℝ :=
  familyD q ^ 24 / 16 ^ 50 * familyA q ^ 18 * familyC q ^ 8

end GaussianSupport
