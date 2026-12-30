module

public import LogDetAnomalies.PointerDefs

@[expose] public section
noncomputable section

namespace LogDetAnomalies

abbrev Parameters (H E : Type*) := (H → ℝ) × (E → ℝ)

def domain (H E : Type*) : Set (Parameters H E) :=
  {x | (∀ h, x.1 h ∈ Set.Ioo (0:ℝ) 1) ∧ ∀ e, 0 < x.2 e}

def detScore {E H J M : Type*} [DecidableEq E] [Fintype H] [DecidableEq H]
    [Fintype M] (terms : M → Finset J) (c : M → ℝ)
    (a b : E → ℝ) (s : J → ℝ) (R z : ℝ) (α : H → ℝ)
    (A : (H → Bool) → List E) (V : (H → Bool) → Finset E) (u : Parameters H E) : ℝ :=
  ∑ m, c m * ∏ j ∈ terms m, meanValue a b u.2 (s j) (rootTransform (s j) z R)
    (switchProb u.1 α) (A ∘ firstSwitch) (V ∘ secondSwitch)

end LogDetAnomalies
