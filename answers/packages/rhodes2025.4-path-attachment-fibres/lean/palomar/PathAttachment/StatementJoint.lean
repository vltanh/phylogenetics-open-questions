module

public import PathAttachment.StatementSpectrum

@[expose] public section

noncomputable section

namespace PathAttachment

def gapLeft {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, if (A i).edge = j then (A i).left else 0

def gapRight {ι : Type*} [Fintype ι] (A : ι → Atom) (j : ℕ) : ℝ :=
  ∑ i, if (A i).edge = j then (A i).right else 0

def levelMass (t f : ℕ → ℝ) (j : ℕ) := (1 + rawSlope t f j) / 2

def occupied (n : ℕ) (q : ℕ → ℝ) :=
  (Finset.range n).filter (fun j => q j < q (j+1))

def JointValid (n : ℕ) (t f q : ℕ → ℝ) : Prop :=
  0 < decodedStem n t f ∧ q 0 = 0 ∧ q n = 1 ∧
    ∀ j < n, (q j < levelMass t f j ∧ levelMass t f j < q (j+1)) ∨
              (q j = levelMass t f j ∧ levelMass t f j = q (j+1))

def gapLaw (n : ℕ) (t f q : ℕ → ℝ) (j : occupied n q) : Atom :=
  ⟨j.val, levelMass t f j.val - q j.val, q (j.val+1) - levelMass t f j.val⟩

end PathAttachment
