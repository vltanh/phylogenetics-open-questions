module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace NormalizedBreakpoint

/-- Gramm's branching sum at log-base x for k inputs. -/
def mass (k x : ℝ) : ℝ :=
  Real.exp (-(k-1)*x) + Real.exp (-x) + Real.exp (-(k/2)*x)

/-- Finite effective certificate for a normalizer: k/f(k) ≤ r forces k ≤ B(r). -/
def Cutoff (f : ℕ → ℝ) (bound : ℕ → ℕ) : Prop :=
  ∀ k r : ℕ, 0 < k → (k:ℝ) ≤ r*f k → k ≤ bound r

end NormalizedBreakpoint
-- END SHARED DEFINITIONS
