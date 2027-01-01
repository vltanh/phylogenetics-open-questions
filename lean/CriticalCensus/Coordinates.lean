module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

abbrev Frame (d : ℕ) := Vec d ≃ₗ[ℝ] Vec d

def realPoint {d : ℕ} (a : Fin d → ℤ) : Vec d := fun i => a i

def latticeFrame {d : ℕ} (S : Set (Fin d → ℤ)) (L : Frame d) : Prop :=
  ∀ a : Vec d, (∃ v ∈ AddSubgroup.closure S, realPoint v = a) ↔
    ∃ u : Fin d → ℤ, L a = realPoint u

def cube (d : ℕ) : Set (Vec d) := {z | ∀ i, z i ∈ Set.Ico (-(1/2:ℝ)) (1/2)}

def shape {d : ℕ} (L : Frame d) := L ⁻¹' cube d

def wave (a : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * a) : ℂ) * Complex.I)

end CriticalCensus
