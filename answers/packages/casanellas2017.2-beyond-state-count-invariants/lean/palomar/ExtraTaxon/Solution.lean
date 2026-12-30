module

public import ExtraTaxon.Reduced
public import ExtraTaxon.Scores
public import ExtraTaxon.Recovery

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
  exact ExtraTaxon.law_total π hs P

theorem cut_total {X S E : Type} [Fintype X] [Fintype E]
    [Fintype S] (π : S → ℝ) (hs : ∑ s, π s = 1)
    (A : E → Set X) (p : E → ℝ) : ∑ χ, cutLaw π A p χ = 1 := by
  exact ExtraTaxon.cut_total π hs A p

theorem cut_nonnegative {X S E : Type} [Fintype X] [Fintype E]
    (π : S → ℝ) (hπ : ∀ s, 0 ≤ π s)
    (A : E → Set X) (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (χ : X → S) :
    0 ≤ cutLaw π A p χ := by
  exact ExtraTaxon.cut_nonnegative π hπ A p hp χ

theorem grid_spans {X S : Type} [Fintype X]
    (π : S → ℝ) (P : Setoid X) :
    law π P = ∑ a, maskWeight (blend (deterministic (cutBlocks P))) a •
      cutLaw π (blockTree P) (gridPoint a) := by
  exact ExtraTaxon.grid_spans π P

theorem test_iff {X S : Type} [Fintype X]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ ∀ P, L (law π P) = 0 := by
  exact ExtraTaxon.test_iff π L

theorem joint_gram_eq {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (P Q : Setoid X) :
    (∑ χ, law π P χ * law π Q χ) = jointGram π P Q := by
  exact ExtraTaxon.joint_gram_eq π P Q

theorem projection_properties {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    fitted π x ∈ modelSpace X π ∧
      ∀ y ∈ modelSpace X π, pairing y (equations X π x) = 0 := by
  exact ExtraTaxon.projection_properties π x

theorem equations_zero {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π x = 0 ↔ x ∈ modelSpace X π := by
  exact ExtraTaxon.equations_zero π x

theorem equations_idempotent {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    equations X π (equations X π x) = equations X π x := by
  exact ExtraTaxon.equations_idempotent π x

theorem entry_symmetry {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) : entry π χ ψ = entry π ψ χ := by
  exact ExtraTaxon.entry_symmetry π χ ψ

theorem equations_apply {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) (χ : X → S) :
    equations X π x χ = ∑ ψ, entry π χ ψ * x ψ := by
  exact ExtraTaxon.equations_apply π x χ

theorem equations_coordinate {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    modelTest π ((LinearMap.proj χ).comp (equations X π)) := by
  exact ExtraTaxon.equations_coordinate π χ

theorem complete_system {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) :
    modelTest π L ↔ L = L.comp (equations X π) := by
  exact ExtraTaxon.complete_system π L

theorem complete_expansion {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (L : ((X → S) → ℝ) →ₗ[ℝ] ℝ) (h : modelTest π L)
    (x : (X → S) → ℝ) :
    L x = ∑ χ, L (unitPoint χ) * equations X π x χ := by
  exact ExtraTaxon.complete_expansion π L h x

theorem equations_covariant {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (x : (X → S) → ℝ) :
    equations Y ρ (permute (patternPerm e g) x) =
      permute (patternPerm e g) (equations X π x) := by
  exact ExtraTaxon.equations_covariant e g π ρ h x

theorem entry_covariant {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (e : X ≃ Y) (g : S ≃ T) (π : S → ℝ) (ρ : T → ℝ)
    (h : ∀ s, ρ (g s) = π s) (χ ψ : X → S) :
    entry ρ (patternPerm e g χ) (patternPerm e g ψ) = entry π χ ψ := by
  exact ExtraTaxon.entry_covariant e g π ρ h χ ψ

theorem entry_table {X Y S : Type} [Fintype X] [Fintype Y] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) (φ ω : Y → S)
    (h : frequencyTable χ ψ = frequencyTable φ ω) :
    entry π χ ψ = entry π φ ω := by
  exact ExtraTaxon.entry_table π χ ψ φ ω h

theorem moment_eq {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) :
    moment π χ ψ = ∑ P : Setoid X, law π P χ * law π P ψ := by
  exact ExtraTaxon.moment_eq π χ ψ

theorem reduced_equations {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    equations X π (unitPoint χ) = reducedRow π χ := by
  exact ExtraTaxon.reduced_equations π χ

theorem entry_reduced {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ ψ : X → S) :
    entry π χ ψ = reducedRow π χ ψ := by
  exact ExtraTaxon.entry_reduced π χ ψ

theorem pythagoras {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (x-y) (x-y) =
      pairing (equations X π x) (equations X π x) +
        pairing (fitted π x - y) (fitted π x - y) := by
  exact ExtraTaxon.pythagoras π x y h

theorem closest_fit {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) (h : y ∈ modelSpace X π) :
    pairing (equations X π x) (equations X π x) ≤ pairing (x-y) (x-y) ∧
    (pairing (equations X π x) (equations X π x) = pairing (x-y) (x-y) ↔
      fitted π x = y) := by
  exact ExtraTaxon.closest_fit π x y h

theorem stable {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x y : (X → S) → ℝ) :
    let R := equations X π
    pairing (R x - R y) (R x - R y) ≤ pairing (x-y) (x-y) := by
  exact ExtraTaxon.stable π x y

theorem frame_bound {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (χ : X → S) :
    (∑ ψ, (entry π χ ψ)^2) = entry π χ χ ∧ entry π χ χ ≤ 1 := by
  exact ExtraTaxon.frame_bound π χ

theorem pair_score {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = pairing (equations X π x) (equations X π x) := by
  exact ExtraTaxon.pair_score π x

theorem pair_zero {X S : Type} [Fintype X] [Fintype S]
    (π : S → ℝ) (x : (X → S) → ℝ) :
    (∑ χ, ∑ ψ, x χ * x ψ * entry π χ ψ) = 0 ↔ x ∈ modelSpace X π := by
  exact ExtraTaxon.pair_zero π x

theorem law_specializes {k : ℕ} (π : State k → ℝ) : law (X := Leaf k) π = cluster π := by
  exact ExtraTaxon.law_specializes π

theorem contrast_assemble {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    contrast π a b (assemble π c) = c ⊥ := by
  exact ExtraTaxon.contrast_assemble π hπ a b hab c

theorem recover_assemble {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (c : Coefficients k) :
    recover π a b (assemble π c) = c := by
  exact ExtraTaxon.recover_assemble π hπ a b hab c

theorem columns_independent {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    LinearIndependent ℝ (cluster π) := by
  exact ExtraTaxon.columns_independent π hπ a b hab

theorem mixtureSpan_finrank {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (mixtureSpan π) = Fintype.card (Partition k) := by
  exact ExtraTaxon.mixtureSpan_finrank π hπ a b hab

theorem affine_dimension {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range (cluster π))) + 1 =
      Fintype.card (Partition k) := by
  exact ExtraTaxon.affine_dimension π hπ a b hab

theorem residual_iff_mem {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (X : Point k) :
    residual π a b X = 0 ↔ X ∈ mixtureSpan π := by
  exact ExtraTaxon.residual_iff_mem π hπ a b hab X

theorem invariant_factorization {k : ℕ}
    (π : State k → ℝ) (hπ : ∀ s, 0 < π s)
    (a b : State k) (hab : π a ≠ π b) (L : Point k →ₗ[ℝ] ℝ) :
    (∀ P, L (cluster π P) = 0) ↔ L = L.comp (residualMap π a b) := by
  exact ExtraTaxon.invariant_factorization π hπ a b hab L

end ExtraTaxonChallenge
