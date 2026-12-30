module

public import ExtraTaxon.CellDefs

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ExtraTaxonChallenge
open ExtraTaxon
open Finset
open scoped Classical

theorem law_total {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (hs : ∑ s, π s = 1) (P : Setoid X) :
    ∑ χ, law π P χ = 1 := by
  sorry

theorem cut_total {X S E : Type} [Fintype X] [Fintype E]
    [Fintype S] (π : S → ℝ) (hs : ∑ s, π s = 1)
    (A : E → Set X) (p : E → ℝ) : ∑ χ, cutLaw π A p χ = 1 := by
  sorry

theorem cut_nonnegative {X S E : Type} [Fintype X] [Fintype E]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (A : E → Set X) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (χ : X → S) :
    0 ≤ cutLaw π A p χ := by
  sorry

theorem grid_spans {X S : Type} [Fintype X]
    (π : S → ℝ) (P : Setoid X) :
    law π P = ∑ a, maskWeight (blend (deterministic (cutBlocks P))) a •
      cutLaw π (blockTree P) (gridPoint a) := by
  sorry

theorem test_iff {X S : Type} [Fintype X]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ ∀ P, L (law π P) = 0 := by
  sorry

theorem joint_gram_eq {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (P Q : Setoid X) :
    (∑ χ, law π P χ * law π Q χ) = jointGram π P Q := by
  sorry

theorem projection_properties {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    fitted π x ∈ modelSpace X π ∧
      ∀ y ∈ modelSpace X π, pairing y (equations X π x) = 0 := by
  sorry

theorem equations_zero {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π x = 0 ↔ x ∈ modelSpace X π := by
  sorry

theorem equations_idempotent {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π (equations X π x) = equations X π x := by
  sorry

theorem entry_symmetry {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) : entry π χ ψ = entry π ψ χ := by
  sorry

theorem equations_apply {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) (χ : X → S) :
    equations X π x χ = ∑ ψ, entry π χ ψ * x ψ := by
  sorry

theorem equations_coordinate {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    modelTest π ((LinearMap.proj χ).comp (equations X π)) := by
  sorry

theorem complete_system {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ L = L.comp (equations X π) := by
  sorry

theorem complete_expansion {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) (h : modelTest π L)
    (x : (X → S) → ℝ) :
    L x = ∑ χ, L (unitPoint χ) * equations X π x χ := by
  sorry

theorem equations_covariant {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (x : (X → S) → ℝ) :
    equations Y ρ (permute (patternPerm e g) x) =
      permute (patternPerm e g) (equations X π x) := by
  sorry

theorem entry_covariant {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (χ ψ : X → S) :
    entry ρ (patternPerm e g χ) (patternPerm e g ψ) = entry π χ ψ := by
  sorry

theorem entry_table {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) (φ ω : Y → S)
    (h : frequencyTable χ ψ = frequencyTable φ ω) :
    entry π χ ψ = entry π φ ω := by
  sorry

theorem moment_eq {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) :
    moment π χ ψ = ∑ P : Setoid X, law π P χ * law π P ψ := by
  sorry

theorem reduced_equations {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    equations X π (unitPoint χ) = reducedRow π χ := by
  sorry

theorem entry_reduced {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) :
    entry π χ ψ = reducedRow π χ ψ := by
  sorry

theorem pythagoras {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (x-y) (x-y) =
      pairing (equations X π x) (equations X π x) +
        pairing (fitted π x - y) (fitted π x - y) := by
  sorry

theorem closest_fit {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (equations X π x) (equations X π x) ≤ pairing (x-y) (x-y) ∧
    (pairing (equations X π x) (equations X π x) = pairing (x-y) (x-y) ↔
      fitted π x = y) := by
  sorry

theorem stable {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) :
    let R := equations X π
    pairing (R x - R y) (R x - R y) ≤ pairing (x-y) (x-y) := by
  sorry

theorem frame_bound {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    (∑ ψ, (entry π χ ψ)^2) = entry π χ χ ∧ entry π χ χ ≤ 1 := by
  sorry

theorem pair_score {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = pairing (equations X π x) (equations X π x) := by
  sorry

theorem pair_zero {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = 0 ↔ x ∈ modelSpace X π := by
  sorry

theorem law_specializes {k : ℕ} (π : State k → ℝ) : law (X := Leaf k) π = cluster π := by
  sorry

theorem contrast_assemble {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    contrast π a b (assemble π c) = c ⊥ := by
  sorry

theorem recover_assemble {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    recover π a b (assemble π c) = c := by
  sorry

theorem columns_independent {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    LinearIndependent ℝ (cluster π) := by
  sorry

theorem mixtureSpan_finrank {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (mixtureSpan π) = Fintype.card (Partition k) := by
  sorry

theorem affine_dimension {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (cluster π))) + 1 =
      Fintype.card (Partition k) := by
  sorry

theorem residual_iff_mem {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (X : Point k) :
    residual π a b X = 0 ↔ X ∈ mixtureSpan π := by
  sorry

theorem invariant_factorization {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (L : Point k →ₗ[ℝ] ℝ) :
    (∀ P, L (cluster π P) = 0) ↔ L = L.comp (residualMap π a b) := by
  sorry

end ExtraTaxonChallenge
