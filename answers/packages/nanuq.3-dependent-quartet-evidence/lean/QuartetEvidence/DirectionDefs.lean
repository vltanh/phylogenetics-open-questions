module

public import QuartetEvidence.Defs

@[expose] public section

namespace QuartetEvidence
noncomputable section

/-- One account for an ordered pair of labels with a predictable stake. -/
def directed {Ω : Type*} (label : Ω → Fin 3) (i j : Fin 3)
    (b : List Ω → ℝ) : List Ω → ℝ :=
  wealth (fun h x => multiplier (b h) i j (label x))

def Star (p : Fin 3 → ℝ) : Prop := ∀ i j, p i = p j

/-- Closed tree ray with designated major category. -/
def TreeRay (p : Fin 3 → ℝ) (r : Fin 3) : Prop :=
  (∀ i, p i ≤ p r) ∧ ∀ i j, i ≠ r → j ≠ r → p i = p j

def SoundSigns (p : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → Prop) : Prop :=
  ∀ i j, R i j → p j < p i

def KeepsStar (R : Fin 3 → Fin 3 → Prop) : Prop := ∀ i j, ¬ R i j

def KeepsRay (R : Fin 3 → Fin 3 → Prop) (r : Fin 3) : Prop :=
  ∀ i j, R i j → i = r

/-- A miss at the current sample size, regardless of earlier crossings. -/
def missed {Ω : Type*} (w : List Ω → ℝ) (δ : ℝ) (h : List Ω) : ℝ := by
  classical
  exact if δ * w h < 1 then 1 else 0

end
end QuartetEvidence
