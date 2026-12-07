module

public import BinaryStack.Results

public section

namespace BinaryStackChallenge

open BinaryStack
open scoped BigOperators

/-- A binary network with `m` vertices and `n` leaves has `(m + 1 - 2*n)/2` reticulations. -/
theorem binary_degree_count {n m : ℕ} (N : Network n m) (hN : N.valid)
    (hB : N.binary) : 2 * N.reticulationCount + 2 * n = m + 1 := by
  exact BinaryStack.binary_degree_count N hN hB

/-- Equal full profiles of valid binary networks force equal reticulation counts. -/
theorem equal_reticulation_counts {n m m' : ℕ} (N : Network n m) (M : Network n m')
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (hP : N.profile = M.profile) : N.reticulationCount = M.reticulationCount := by
  exact BinaryStack.equal_reticulation_counts N M hN hM bN bM hP

/-- The published augmented-profile encoding gives the isomorphism once the collapses are verified. -/
theorem collapse_iso_of_augmented {n m m' c c' : ℕ}
    (N : Network n m) (M : Network n m') (C : Network n c) (D : Network n c')
    (hC : CollapseMatches N C) (hD : CollapseMatches M D)
    (vC : C.valid) (vD : D.valid) (sC : C.stackFree) (sD : D.stackFree)
    (oC : C.orchard) (hP : C.augmented = D.augmented) (rim : ReichlingEncoding) :
    CollapseIso N M := by
  exact BinaryStack.collapse_iso_of_augmented N M C D hC hD vC vD sC sD oC hP rim

end BinaryStackChallenge
