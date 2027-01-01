module

public import NNISPRGap.Construction
public import NNISPRGap.Core

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem local_edits {Ω E X R : Type} [Fintype Ω] [Fintype E] [Fintype R]
    {n : ℕ} (G : Construction Ω E X R n) (q : Scale n) :
    edit G.D q (G.F (G.lift trap)) (G.F (G.lift mode)) ∧
    (∀ x ∈ G.boundary, edit G.D q (G.F x) (G.F (G.lift trap))) ∧
    ∀ x, x ≠ G.lift mode → ∃ y, share G.k x y ∧ edit G.D q (G.F x) (G.F y) := by
  sorry


end NNISPRGap
