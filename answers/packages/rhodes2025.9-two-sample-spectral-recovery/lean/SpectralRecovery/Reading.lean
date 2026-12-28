module

public import SpectralRecovery.LayerData
public import SpectralRecovery.MarkedData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

open MeasureTheory

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]

def contrastLaw (μ : Measure Ω) (X : ι → Contrast Ω) :=
  μ.map (fun w i => (X i).z w)

/-- A measurable reading of specified prefix times from the vector of pair contrasts.
The event includes the prescribed mergers, their order and the absence of extra mergers. -/
structure Reading (ι J : Type) [Fintype ι] [Fintype J] where
  lo : J → ℝ
  hi : J → ℝ
  nonempty : ∀ i, lo i < hi i
  event : Set (J → ℝ) → Set (ι → ℝ)
  measurable : ∀ s, MeasurableSet s → MeasurableSet (event s)

variable {J : Type} [Fintype J]

def Reading.HasDensity (R : Reading ι J) (μ : Measure (ι → ℝ)) (f : (J → ℝ) → ℝ) :=
  ∀ s : Set (J → ℝ), MeasurableSet s →
    (μ (R.event s)).toReal =
      ∫ t in s, f t ∂(volume.restrict {t | Box R.lo R.hi t})

variable {E F I : Type} [Fintype E] [Fintype F] {G : Layers E}

/-- A design specifies the same labelled merger experiment in both models.
Its probabilities are computed separately from each population system. -/
def Cover.Design (C : Cover G I) (H : Layers F) (K : ℕ) (L : I → ℕ)
    (μ ν : Measure (ι → ℝ)) :=
  ∀ k : I → ℕ, (∀ i, k i < K) →
    ∃ (P : Type) (_ : Fintype P) (_ : LinearOrder P) (A : Plan C (L+k) P)
      (R : Reading ι A.batch.Steps), R.HasDensity μ (A.prefixDensity G) ∧
        R.HasDensity ν (A.prefixDensity H)

/-- Waiting factor for a list of merger times and post-merger hazards. -/
def waits (a b h : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => Real.exp (-h*(b-a))
  | (t,k)::ls => Real.exp (-h*(t-a)) * waits t b k ls

def lastHazard (h : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => h
  | (_,k)::ls => lastHazard k ls

def decays (h : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (t,k)::ls => Real.exp (-(h-k)*t) * decays k ls

end
end SpectralRecovery.Packets
