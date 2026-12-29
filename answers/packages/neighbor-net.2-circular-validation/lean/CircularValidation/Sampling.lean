module

public import CircularValidation.Framework

set_option autoImplicit false

@[expose] public section

namespace CircularValidation
noncomputable section
open Finset
open scoped Classical

open MeasureTheory

variable {n s : ℕ} {Ω : Type} [MeasurableSpace Ω]

def expected (μ : Measure Ω) (D : Ω → Distance n) : Distance n :=
  fun i j => ∫ w, D w i j ∂μ

def average (D : Ω → Distance n) (v : Fin s → Ω) : Distance n :=
  fun i j => (∑ k, D (v k) i j) / (s:ℝ)

def riskBound (n s : ℕ) (L ε : ℝ) :=
  (chords n).card * (2 * Real.exp (-((s:ℝ)*(2*(ε/L)^2))))

def hoeffdingRadius (n s : ℕ) (L α : ℝ) :=
  L * Real.sqrt (Real.log (2*(chords n).card/α)/(2*(s:ℝ)))

end
end CircularValidation
