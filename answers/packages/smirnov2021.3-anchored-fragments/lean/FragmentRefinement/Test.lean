module
public import FragmentRefinement.Clearance

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

def BelowTips (C : Finset X) (tip : X → ℝ) (obs : Observations X) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ h, obs i j = some h → h < tip i ∧ h < tip j

def ConsistentColors (C : Finset X) (obs : Observations X) : Prop :=
  ∀ w : ℝ, ∃ A ⊆ C, ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → w ≤ v →
    ((i ∈ A ↔ j ∈ A) ↔ w < v)

end FragmentRefinement
