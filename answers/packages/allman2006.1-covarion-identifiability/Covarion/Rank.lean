import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The star witness after changing each leaf to an eigenfunction basis.
A zero-time leaf selects the ancestral base. The remaining word contributes
a nonzero product of eigenfunction values and a power of a word-specific node. -/
namespace Covarion

open scoped BigOperators
variable {B W : Type*} [Fintype B] [DecidableEq B] {c : ℕ}

def moments (z : W → ℝ) (coeff : B → W → ℝ) :
    Matrix (B × Fin c) (B × W) ℝ :=
  fun h col => if h.1 = col.1 then coeff h.1 col.2 * z col.2 ^ (h.2 : ℕ) else 0

/-- A dimension-optimal set of distinct word nodes gives full row rank,
expressed as triviality of the left kernel of the entire observable matrix. -/
theorem moments_left_kernel (z : W → ℝ) (coeff : B → W → ℝ)
    (choose : Fin c → W) (distinct : Function.Injective (z ∘ choose))
    (nz : ∀ b j, coeff b (choose j) ≠ 0) (v : B × Fin c → ℝ)
    (kernel : ∀ col, (∑ h, v h * moments z coeff h col) = 0) : v = 0 := by
  funext h
  obtain ⟨b,i⟩ := h
  have zero : (fun j : Fin c => v (b,j)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero distinct
    intro j
    have e := kernel (b, choose j)
    rw [Fintype.sum_prod_type] at e
    simp [moments, mul_left_comm, mul_comm, mul_assoc, ← Finset.mul_sum] at e
    simpa [Function.comp_def, mul_comm] using (e.resolve_left (nz b j))
  exact congrFun zero i

end Covarion
