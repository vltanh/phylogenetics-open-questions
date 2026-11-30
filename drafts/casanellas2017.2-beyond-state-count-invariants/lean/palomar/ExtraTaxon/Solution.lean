import ExtraTaxon.Recovery

namespace ExtraTaxonChallenge

open ExtraTaxon
open scoped BigOperators

variable {k : ℕ}

theorem contrast_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    contrast π a b (assemble π c) = c ⊥ := by
  exact ExtraTaxon.contrast_assemble π hπ a b hab c

theorem recover_assemble (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    recover π a b (assemble π c) = c := by
  exact ExtraTaxon.recover_assemble π hπ a b hab c

theorem columns_independent (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    LinearIndependent ℝ (cluster π) := by
  exact ExtraTaxon.columns_independent π hπ a b hab

theorem mixtureSpan_finrank (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (mixtureSpan π) = Fintype.card (Partition k) := by
  exact ExtraTaxon.mixtureSpan_finrank π hπ a b hab

theorem affine_dimension (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (cluster π))) + 1 =
      Fintype.card (Partition k) := by
  exact ExtraTaxon.affine_dimension π hπ a b hab

theorem residual_iff_mem (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (X : Point k) :
    residual π a b X = 0 ↔ X ∈ mixtureSpan π := by
  exact ExtraTaxon.residual_iff_mem π hπ a b hab X

theorem invariant_factorization (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (L : Point k →ₗ[ℝ] ℝ) :
    (∀ P, L (cluster π P) = 0) ↔ L = L.comp (residualMap π a b) := by
  exact ExtraTaxon.invariant_factorization π hπ a b hab L

end ExtraTaxonChallenge
