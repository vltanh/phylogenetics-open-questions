module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

def isLaw {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def productLaw {Ω : Type} (k : ℕ) (p : Ω → ℝ) (sample : Fin k → Ω) : ℝ :=
  iidMass p sample

/-- Sign with a closed uncertainty interval at zero. -/
def guarded (t x : ℝ) : ℤ :=
  if t < x then 1 else if x < -t then -1 else 0

end SnpOracleNoise
