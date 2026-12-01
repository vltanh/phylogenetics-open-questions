import Mathlib.Data.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! For two classes and two bases, the first two derivatives of a pendant
base probability distinguish the two hidden states above each observed base. -/
namespace Covarion

open Matrix
open scoped Matrix

/-- Order the states by (class, base), with base changing faster.
The four switching rates are indexed by their source state. -/
def binaryGenerator (p q r s a b d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p+a), p, a, 0; q, -(q+b), 0, b; d, 0, -(r+d), r; 0, e, s, -(s+e)]

def baseOne : Fin 4 → ℝ := ![0,1,0,1]

theorem binary_jets (p q r s a b d e : ℝ)
    (different : p ≠ r ∨ q ≠ s) (activeZero : p = r → p ≠ 0)
    (activeOne : q = s → q ≠ 0) :
    let G := binaryGenerator p q r s a b d e
    let first := G *ᵥ baseOne
    let second := G *ᵥ first
    (first 0 ≠ first 2 ∨ second 0 ≠ second 2) ∧
    (first 1 ≠ first 3 ∨ second 1 ≠ second 3) := by
  simp [binaryGenerator, baseOne, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  constructor
  · by_cases h : p = r
    · subst r
      have hq := different.resolve_left (fun h => h rfl)
      right
      intro he
      apply hq
      apply (mul_left_cancel₀ (activeZero rfl))
      linarith
    · exact Or.inl h
  · by_cases h : q = s
    · subst s
      have hp := different.resolve_right (fun h => h rfl)
      right
      intro he
      apply hp
      apply (mul_left_cancel₀ (activeOne rfl))
      linarith
    · exact Or.inl h

end Covarion
