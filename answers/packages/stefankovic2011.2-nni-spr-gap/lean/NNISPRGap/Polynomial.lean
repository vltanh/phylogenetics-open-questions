module

public import NNISPRGap.Apply

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem joint_separation {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [Fintype X] [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n)
    (hn : 5 ≤ n) {L : ℝ} (hL : 1000000 ≤ L) (hs : (n:ℝ) ≤ Real.exp (L/100000))
    (hN : 100000000000*(n:ℝ)^2 ≤ (N:ℝ)*Real.exp (-L)) :
    failure G L (fun _ => uniformJC E) N ≤
      Real.exp (-((N:ℝ)*Real.exp (-L))/(20000000000*n)) := by
  sorry


end NNISPRGap
