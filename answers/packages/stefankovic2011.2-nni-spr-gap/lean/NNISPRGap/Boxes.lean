module

public import NNISPRGap.Profile

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem box_legal {E : Type} {a b : E → ℝ} {r : ℝ} (ha : legal a)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ box a r) :
    legal b ∧ ∀ e c, r * change (a e) c ≤ change (b e) c := by
  sorry

theorem floor_legal {E : Type} {a : E → ℝ} {δ : ℝ} (ha : legal a)
    (hδ : δ ∈ Set.Icc (0:ℝ) (3/4)) :
    legal (floorAt a δ) ∧ ∀ e c, (1-δ) * change (a e) c ≤ change (floorAt a δ e) c := by
  sorry

theorem compare_integral {E X : Type} [Fintype E] [Fintype X] {N : ℕ}
    (f : Report E X) (d : Fin N → X) {μ : Measure (E → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, legal a) {r v : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ a, legal a → v ≤ μ.real (box a r)) :
    v * r ^ (Fintype.card E * N) * peak f d ≤ integrated f d μ ∧
      integrated f d μ ≤ peak f d := by
  sorry


end NNISPRGap
