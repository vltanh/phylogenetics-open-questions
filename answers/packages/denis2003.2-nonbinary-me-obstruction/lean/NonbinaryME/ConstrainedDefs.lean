import NonbinaryME.BinaryDefs

namespace NonbinaryME

noncomputable def NonnegativeMinimizes {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ y, (∀ e, 0 ≤ y e) → loss w d M x ≤ loss w d M y

noncomputable def constrainedWitness : BinaryEdge → ℝ :=
  ![26 / 33, 41 / 33, 41 / 33, 56 / 33, 0]

end NonbinaryME
