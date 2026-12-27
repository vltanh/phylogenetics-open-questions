module
public import SnpOracleNoise.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

/-- Population decision from signs of the polynomial tests. -/
def signDecision {Ω I γ : Type} (P : I → MvPolynomial Ω ℝ)
    (decode : (I → ℤ) → γ) (t : ℝ) (p : Ω → ℝ) : γ :=
  decode fun i => guarded t (MvPolynomial.eval p (P i))

/-- Loss probability of a decision based on empirical cell frequencies. -/
def signRisk {Ω I γ : Type} [Fintype Ω] [DecidableEq Ω]
    (P : I → MvPolynomial Ω ℝ) (decode : (I → ℤ) → γ)
    (p : Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ := by
  classical
  exact ∑ x : Fin k → Ω,
    if signDecision P decode t (fun i => (∑ j, if x j = i then (1:ℝ) else 0) / k) ≠
      signDecision P decode 0 p then iidMass p x else 0

end SnpOracleNoise
