module

public import DistanceMoments.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

@[expose] public section

namespace DistanceMoments
noncomputable section
open Finset

variable {X H Ω : Type} [Fintype H] [MeasurableSpace Ω]
open MeasureTheory


def observedMean (μ : Measure Ω) (ε : Ω → Metric X) (p : H → ℝ)
    (Z : Switch H → Metric X) : Metric X :=
  fun xy => expect p (fun s => ∫ w, (Z s + ε w) xy ∂μ)

def observed (μ : Measure Ω) (ε : Ω → Metric X) (p : H → ℝ)
    (Z : Switch H → Metric X) (Q : Quartet X) : ContrastMoments X :=
  let W := fun s w => Z s + ε w - observedMean μ ε p Z
  let Y := fun s w => Q.eval (W s w)
  ⟨expect p (fun s => ∫ w, (Y s w)^2 ∂μ),
   expect p (fun s => ∫ w, (Y s w)^3 ∂μ),
   expect p (fun s => ∫ w, (Y s w)^4 ∂μ),
   fun xy => expect p (fun s => ∫ w, W s w xy * Y s w ∂μ)⟩

def errorMoments (μ : Measure Ω) (ε : Ω → Metric X) (Q : Quartet X) : ContrastMoments X :=
  ⟨∫ w, (Q.eval (ε w))^2 ∂μ, ∫ w, (Q.eval (ε w))^3 ∂μ, ∫ w, (Q.eval (ε w))^4 ∂μ,
   fun xy => ∫ w, ε w xy * Q.eval (ε w) ∂μ⟩

structure CenteredError (μ : Measure Ω) (ε : Ω → Metric X) (Q : Quartet X) : Prop where
  marginal : ∀ xy, Integrable (fun w => ε w xy) μ
  zero_mean : ∀ xy, (∫ w, ε w xy ∂μ) = 0
  second : Integrable (fun w => (Q.eval (ε w))^2) μ
  third : Integrable (fun w => (Q.eval (ε w))^3) μ
  fourth : Integrable (fun w => (Q.eval (ε w))^4) μ
  cross : ∀ xy, Integrable (fun w => ε w xy * Q.eval (ε w)) μ

def correct (m e : ContrastMoments X) : ContrastMoments X :=
  ⟨m.v - e.v,m.t - e.t,m.q - 6 * (m.v - e.v) * e.v - e.q,m.g - e.g⟩

end
end DistanceMoments
