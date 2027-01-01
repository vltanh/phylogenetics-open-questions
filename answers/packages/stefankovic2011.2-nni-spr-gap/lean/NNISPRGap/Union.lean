module

public import NNISPRGap.Failures
public import NNISPRGap.Chernoff

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem chance_mono {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p)
    {A B : X → Prop} (h : ∀ x, A x → B x) :
    chance p A ≤ chance p B := by
  sorry

theorem chance_or {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p)
    (A B : X → Prop) :
    chance p (fun x => A x ∨ B x) ≤ chance p A + chance p B := by
  sorry

theorem chance_exists {X R : Type} [Fintype X] [Fintype R] {p : Distribution X} (hp : pmf p)
    (A : R → X → Prop) :
    chance p (fun x => ∃ i, A i x) ≤ ∑ i, chance p (A i) := by
  sorry


end NNISPRGap
