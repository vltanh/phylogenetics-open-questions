module

public import BinaryStack.Model

public section

namespace BinaryStack

-- BEGIN BRANCHING TARGET
/-- Lemma 1. Orchard branching profiles have two leaves and no doubles or branching clones. -/
theorem branching_vectors {n m : ℕ} (N : Network n m) (hv : N.valid) (ho : N.orchard)
    (u : Vertex m) (hu : N.branching u) :
    (∃ a b : Fin n, a ≠ b ∧ 0 < N.paths u a ∧ 0 < N.paths u b) ∧
    (∀ v, v ≠ u → (∃ x, N.paths u x ≠ 2 * N.paths v x)) ∧
    ∀ v, v ≠ u → N.branching v → N.paths u ≠ N.paths v := by
-- END BRANCHING TARGET
  sorry -- Follow a full reduction until one of the relevant branching vertices disappears.

-- BEGIN AUGMENTED TARGET
/-- The construction inside Theorem 2, which does not use the encoding theorem. -/
theorem predicted_collapse_profile {n m m' v : ℕ} (N : Network n m) (M : Network n m')
    (C : Network n v) (hn : 2 ≤ n)
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (oN : N.orchard) (hP : N.profile = M.profile) (hC : CollapseMatches M C) :
    C.augmented = predicted N.profile := by
-- END AUGMENTED TARGET
  sorry -- Count binary reticulations by profile class and preserve the paths through each class.

-- BEGIN BINARY TARGET
/-- Theorem 2. Binary realizations have the same stack identification. -/
theorem binary_stack_identification {n m m' : ℕ} (N : Network n m) (M : Network n m')
    (hN : N.valid) (hM : M.valid) (bN : N.binary) (bM : M.binary)
    (oN : N.orchard) (hP : N.profile = M.profile) (rim : ReichlingEncoding) :
    CollapseIso N M ∧
      ∃ m'' : ℕ, ∃ C : Network n m'', C.valid ∧ CollapseMatches M C := by
-- END BINARY TARGET
  sorry -- Exclude parallel arcs and apply the published in-degree-augmented encoding.

end BinaryStack
