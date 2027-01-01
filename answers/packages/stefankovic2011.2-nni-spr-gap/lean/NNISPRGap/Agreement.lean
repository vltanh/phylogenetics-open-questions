module

public import NNISPRGap.Source
public import NNISPRGap.Rare

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem probability_error {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) (A : X → Prop) (B : (E → Letter) → Prop)
    (h : ∀ z, (flips z).card < 2 → (A (f z) ↔ B z)) :
    |chance (site f a) A - chance (massAt a) B| ≤ total a ^ 2 := by
  sorry

theorem edge_chance {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) (e : E) :
    chance (massAt a) (fun z => z e ≠ 0) = a e := by
  sorry


end NNISPRGap
