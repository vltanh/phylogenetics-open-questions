module

public import SpectralRecovery.Model

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

variable {ι R : Type*} [Fintype ι] [Fintype R]

/-- The mass of a vector in a finite mixture, with coincidences collected. -/
def coefficient (x : R → ι → ℝ) (c : R → ℝ) (u : ι → ℝ) :=
  ∑ r, if x r = u then c r else 0

def transform (x : R → ι → ℝ) (c : R → ℝ) (φ : ι → ℝ → ℝ) :=
  ∑ r, c r * ∏ i, φ i (x r i)

def density (x : R → ι → ℝ) (c : R → ℝ) (t : ι → ℝ) :=
  transform x c (fun i r => Real.exp (-r * t i))

def powers (x : R → ι → ℝ) (c : R → ℝ) (n : ι → ℕ) :=
  transform x c (fun i r => r ^ n i)

def Box (a b t : ι → ℝ) := ∀ i, a i < t i ∧ t i < b i

open MeasureTheory

def BoxLaw (a b : ι → ℝ) (f g : (ι → ℝ) → ℝ) :=
  ∀ s : Set (ι → ℝ), MeasurableSet s →
    (∫ t in s, f t ∂(volume.restrict {t | Box a b t})) =
    (∫ t in s, g t ∂(volume.restrict {t | Box a b t}))


end
end SpectralRecovery.Packets
