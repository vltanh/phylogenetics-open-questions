import ExtraTaxon.Defs

/-! Deliberate target placeholders only; no project proof imports. -/

namespace ExtraTaxonChallenge

open ExtraTaxon
open scoped BigOperators

variable {k : ℕ}

theorem contrast_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    contrast π a b (assemble π c) = c ⊥ := by
  sorry

theorem recover_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    recover π a b (assemble π c) = c := by
  sorry

theorem columns_independent (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    LinearIndependent ℝ (cluster π) := by
  sorry

theorem mixtureSpan_finrank (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (mixtureSpan π) = Fintype.card (Partition k) := by
  sorry

theorem affine_dimension (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (cluster π))) + 1 =
      Fintype.card (Partition k) := by
  sorry

theorem residual_iff_mem (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (X : Point k) :
    residual π a b X = 0 ↔ X ∈ mixtureSpan π := by
  sorry

theorem invariant_factorization (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (L : Point k →ₗ[ℝ] ℝ) :
    (∀ P, L (cluster π P) = 0) ↔ L = L.comp (residualMap π a b) := by
  sorry

end ExtraTaxonChallenge
