module

public import PathAttachment.StatementFeasibility

@[expose] public section

noncomputable section

namespace PathAttachment

def centeredIndex (m : ℕ) (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 1 - (m : ℝ)

def splitEpsilon (a : Atom) (m : ℕ) : ℝ := min a.left a.right / ((m : ℝ) + 1)

def splitAtom (a : Atom) (m : ℕ) (i : Fin m) : Atom where
  edge := a.edge
  left := (a.left + splitEpsilon a m * centeredIndex m i) / (m : ℝ)
  right := (a.right - splitEpsilon a m * centeredIndex m i) / (m : ℝ)

abbrev RefinedIndex {ι : Type*} (i : ι) (m : ℕ) := {j : ι // j ≠ i} ⊕ Fin m

def refinedAtoms {ι : Type*} (A : ι → Atom) (i : ι) (m : ℕ) :
    RefinedIndex i m → Atom := Sum.elim (fun j => A j.val) (splitAtom (A i) m)

end PathAttachment
