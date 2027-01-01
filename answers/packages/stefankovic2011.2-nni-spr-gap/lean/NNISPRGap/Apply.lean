module

public import NNISPRGap.Samples
public import NNISPRGap.Separation
public import NNISPRGap.Uniform
public import NNISPRGap.Concentration

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem both_weights {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n) (q : Scale n)
    (hs : q.s = Real.exp (-q.L)) (ht : 100000*(n:ℝ)*q.H^2 ≤ q.s)
    (hN : abundant q N) {μ : Ω → Measure (E → ℝ)}
    (hμ : ∀ x (d : Fin N → X), covered q (G.F x) d (integrated (G.F x) d (μ x))) :
    failure G q.L μ N ≤ failureBound q N := by
  sorry


end NNISPRGap
