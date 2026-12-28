import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
open Matrix MeasureTheory

noncomputable section

namespace NonreversibleLogdet
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
variable (μ : Measure Ω)

-- BEGIN SHARED DEFINITIONS
structure MarkovTransport (ρ π : n → ℝ) (K : Matrix n n ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row_sum : ∀ i, ∑ j, K i j = 1
  transport : ∀ j, ∑ i, ρ i * K i j = π j

abbrev StationaryKernel (π : n → ℝ) (K : Matrix n n ℝ) : Prop := MarkovTransport π π K

def energy (π f : n → ℝ) : ℝ := ∑ i, π i * (f i)^2

def gram (π : n → ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Pᵀ * Matrix.diagonal π * P

def Nonconstant (f : n → ℝ) : Prop := ∃ i j, f i ≠ f j

def expected (F : Ω → Matrix n n ℝ) : Matrix n n ℝ := fun i j => ∫ ω, F ω i j ∂μ

def EntriesIntegrable (F : Ω → Matrix n n ℝ) : Prop :=
  ∀ i j, Integrable (fun ω => F ω i j) μ

def logdetScore (d g : ℝ) (F : Matrix n n ℝ) : ℝ :=
  (Real.log g - Real.log F.det) / d
-- END SHARED DEFINITIONS

end NonreversibleLogdet

namespace NonreversibleLogdetChallenge
open NonreversibleLogdet
variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

theorem energy_gap (ρ π : n → ℝ) (K : Matrix n n ℝ)
    (hK : MarkovTransport ρ π K) (f : n → ℝ) :
    energy π f - energy ρ (K *ᵥ f) =
      ∑ i, ρ i * ∑ j, K i j * (f j - (K *ᵥ f) i)^2 := by
  sorry

theorem gram_contracts (ρ π : n → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (K P : Matrix n n ℝ) (hK : MarkovTransport ρ π K) :
    (gram π P - gram ρ (K * P)).PosSemidef := by
  sorry

theorem mixture_determinant_order
    (μ : Measure Ω) (hμ : μ Set.univ ≠ 0)
    (ρ π : Ω → n → ℝ) (P K : Ω → Matrix n n ℝ)
    (hρ : ∀ ω i, 0 < ρ ω i)
    (hK : ∀ ω, MarkovTransport (ρ ω) (π ω) (K ω))
    (hProw : ∀ ω i, ∑ j, P ω i j = 1)
    (hPinj : ∀ ω, Function.Injective (P ω).mulVec)
    (hFarInj : ∀ ω, Function.Injective (K ω * P ω).mulVec)
    (hNearInt : EntriesIntegrable μ (fun ω => gram (π ω) (P ω)))
    (hFarInt : EntriesIntegrable μ (fun ω => gram (ρ ω) (K ω * P ω)))
    (x : n → ℝ) (hx : Nonconstant x)
    (S : Set Ω) (hS : 0 < μ S)
    (hKpos : ∀ ω ∈ S, ∀ i j, 0 < K ω i j) :
    (expected μ (fun ω => gram (π ω) (P ω)) -
      expected μ (fun ω => gram (ρ ω) (K ω * P ω))).PosSemidef ∧
    0 < (expected μ (fun ω => gram (ρ ω) (K ω * P ω))).det ∧
    (expected μ (fun ω => gram (ρ ω) (K ω * P ω))).det <
      (expected μ (fun ω => gram (π ω) (P ω))).det := by
  sorry

theorem logdetScore_lt_of_det_lt (d g : ℝ) (hd : 0 < d)
    (A B : Matrix n n ℝ) (hA : 0 < A.det) (hAB : A.det < B.det) :
    logdetScore d g B < logdetScore d g A := by
  sorry

end NonreversibleLogdetChallenge
