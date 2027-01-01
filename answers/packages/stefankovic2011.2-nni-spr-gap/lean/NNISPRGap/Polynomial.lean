module

public import NNISPRGap.Apply

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Theorem A** (`ext:joint`). Separation under uniform change coordinates in the polynomial sample regime given the construction data. -/
theorem joint_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    (hN : 100000000000*(n:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L)) :
    failure G L (fun _ => uniformJC E) N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  obtain ⟨q,hq,hqL,ht⟩ := tiny_noise hn hL hs
  subst L
  have hab : abundant q N := by unfold abundant; rwa [hq]
  have hcov (x : Ω) (d : Fin N → X) := uniform_covered q hq G.edges hab (G.F x) d
  have hb := both_weights G q hq ht hab (μ := fun _ => uniformJC E) hcov
  rwa [failureBound, hq] at hb


end NNISPRGap
