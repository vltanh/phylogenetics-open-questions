module

public import BinaryStack.Results

public section

namespace BinaryStackChallenge

open BinaryStack
open scoped BigOperators

/-- Lemma 1. Orchard branching profiles have two leaves and no doubles or branching clones. -/
theorem branching_vectors {n m : ℕ} (N : Network n m) (hv : N.valid) (ho : N.orchard)
    (u : Vertex m) (hu : N.branching u) :
    (∃ a b : Fin n, a ≠ b ∧ 0 < N.paths u a ∧ 0 < N.paths u b) ∧
    (∀ v, v ≠ u → (∃ x, N.paths u x ≠ 2 * N.paths v x)) ∧
    ∀ v, v ≠ u → N.branching v → N.paths u ≠ N.paths v := by
  exact BinaryStack.branching_vectors N hv ho u hu

/-- The construction inside Theorem 2, which does not use the encoding theorem. -/
theorem predicted_collapse_profile {n m m' v : ℕ} (N : Network n m) (M : Network n m')
    (C : Network n v) (hn : 2 ≤ n)
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (oN : N.orchard) (hP : N.profile = M.profile) (hC : CollapseMatches M C) :
    C.augmented = predicted N.profile := by
  exact BinaryStack.predicted_collapse_profile N M C hn hN hM bN bM oN hP hC

/-- Theorem 2. Binary realizations have the same stack identification. -/
theorem binary_stack_identification {n m m' : ℕ} (N : Network n m) (M : Network n m')
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (oN : N.orchard) (hP : N.profile = M.profile) (rim : ReichlingEncoding) :
    CollapseIso N M ∧
      ∃ m'' : ℕ, ∃ C : Network n m'', C.valid ∧ CollapseMatches M C := by
  exact BinaryStack.binary_stack_identification N M hN hM bN bM oN hP rim

end BinaryStackChallenge
