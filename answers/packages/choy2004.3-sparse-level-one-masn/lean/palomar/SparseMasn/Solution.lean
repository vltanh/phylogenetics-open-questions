module

public import SparseMasn.Main

open scoped BigOperators

@[expose] public section

namespace SparseMasnChallenge

open SparseMasn

/-- State construction for valid level-one networks in Section 2. -/
theorem grammar_exists {n v : ℕ} (N : Network n v)
    (valid : N.Valid) (level : N.LevelOne) :
    ∃ G : Grammar n v, G.Represents N := by
  exact SparseMasn.grammar_exists N valid level

/-- Lemma 1. The recurrence returns the optimum and characterizes positive entries. -/
theorem recurrence_exact {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (score : State v → State w → ℕ)
    (fixed : ∀ u z, score u z = recurrence G H score u z) :
    ∀ u z, (∃ tree, Optimal G H u z tree ∧ score u z = tree.leafCount) ∧
      (0 < score u z ↔ CommonLabel G H u z) := by
  exact SparseMasn.recurrence_exact N M validN validM levelN levelM G H hG hH score fixed

/-- Theorem 1. Sparse evaluation, optimal agreement witness and uniform operation charge. -/
theorem sparse_evaluation :
    ∃ C : ℕ, ∀ {n v w : ℕ} (N : Network n v) (M : Network n w),
      N.Valid → M.Valid → N.LevelOne → M.LevelOne →
      ∃ (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) (tree : Tree n),
        G.Represents N ∧ H.Represents M ∧ P.Correct G H ∧
        Optimal G H (N.root, false) (M.root, false) tree ∧
        P.value (N.root, false) (M.root, false) = tree.leafCount ∧
        P.charges G H ≤ C * (n + supportSize G H) ∧
        P.storage ≤ C * (n + supportSize G H) := by
  exact SparseMasn.sparse_evaluation

/-- Theorem 1. The support bound at given longest root-to-leaf path lengths. -/
theorem height_bound {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (h₁ h₂ : ℕ) (shortN : N.HeightAtMost h₁) (shortM : M.HeightAtMost h₂) :
    supportSize G H ≤ 16 * n * (h₁ + 1) * (h₂ + 1) := by
  exact SparseMasn.height_bound N M validN validM levelN levelM G H hG hH h₁ h₂ shortN shortM

end SparseMasnChallenge
