module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace AnnotationLikelihood

open MeasureTheory

variable {F T X Y : Type*}

noncomputable def average [Fintype F] (π u : F → ℝ) : ℝ :=
  ∑ a, π a * u a

noncomputable def pairLikelihood [Fintype F]
    (π : F → ℝ) (P : F → F → ℝ) (u v : F → ℝ) : ℝ :=
  ∑ a, ∑ b, π a * u a * P a b * v b

noncomputable def twoBranches [Fintype F]
    (π : F → ℝ) (Left Right : F → F → ℝ) (u v : F → ℝ) : ℝ :=
  ∑ r, π r * (∑ a, Left r a * u a) * (∑ b, Right r b * v b)

noncomputable def mixture [Fintype T] (ξ L k : T → ℝ) : ℝ :=
  ∑ t, ξ t * L t * k t

noncomputable def timePosterior [Fintype T] (ξ L : T → ℝ) (t : T) : ℝ :=
  ξ t * L t / (∑ s, ξ s * L s)

noncomputable def correction [Fintype T] (ξ L k : T → ℝ) (u v : ℝ) : ℝ :=
  (∑ t, timePosterior ξ L t * k t) / (u * v)

noncomputable def observationInformation [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) : ℝ :=
  ∑ x, ∑ y, if joint x y = 0 then 0 else
    joint x y * Real.log (joint x y / (p x * q y))

noncomputable def mixedReports [Fintype T] (ξ L : T → ℝ)
    (reports : T → X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ t, timePosterior ξ L t * reports t x y

noncomputable def integratedMixture [MeasurableSpace T] (ξ : Measure T) (L k : T → ℝ) : ℝ :=
  ∫ t, L t * k t ∂ξ

noncomputable def integratedPosterior [MeasurableSpace T]
    (ξ : Measure T) (L : T → ℝ) (t : T) : ℝ :=
  L t / (∫ s, L s ∂ξ)

noncomputable def integratedCorrection [MeasurableSpace T]
    (ξ : Measure T) (L k : T → ℝ) (u v : ℝ) : ℝ :=
  (∫ t, integratedPosterior ξ L t * k t ∂ξ) / (u * v)

end AnnotationLikelihood
