module

public import NNISPRGap.Construction

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def fitting {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    [DecidableEq Ω] {n N : ℕ} (G : Construction Ω E X R n) (L : ℝ)
    (μ : Ω → Measure (E → ℝ)) (d : Fin N → X) : Prop :=
  separated G (fun x => peak (G.F x) d) (N*Real.exp (-L)*L/8) ∧
  separated G (fun x => integrated (G.F x) d (μ x)) (N*Real.exp (-L)*L/8)

def failure {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R] [Fintype X]
    [DecidableEq Ω] {n : ℕ} (G : Construction Ω E X R n) (L : ℝ)
    (μ : Ω → Measure (E → ℝ)) (N : ℕ) : ℝ :=
  chance (iid (mixture G.S G.U (Real.exp (-L))) N) (fun d => ¬ fitting G L μ d)


end NNISPRGap
