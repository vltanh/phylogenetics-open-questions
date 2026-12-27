module

public import PathAttachment.StatementDefs

@[expose] public section

noncomputable section

namespace PathAttachment

def Covers (p : ℕ → ℝ) (C : Finset ℕ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
  (∀ i ∈ C, 0 < p i ∧ 0 < p (i + 1)) ∧
  (∀ j, 0 < p j → j ∈ C ∨ (0 < j ∧ j - 1 ∈ C))

def incidence (C : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ C then 1 else 0) + (if 0 < j ∧ j - 1 ∈ C then 1 else 0)

def coverAtom (p : ℕ → ℝ) (C : Finset ℕ) (i : C) : Atom where
  edge := i.val
  left := p i.val / incidence C i.val
  right := p (i.val + 1) / incidence C (i.val + 1)

end PathAttachment
