module

public import SparseMasn.Sparse

open scoped BigOperators

@[expose] public section

namespace SparseMasn

theorem grammar_exists {n v : ℕ} (N : Network n v)
    (valid : N.Valid) (level : N.LevelOne) :
    ∃ G : Grammar n v, G.Represents N := by
  exact ⟨N.states,Network.represents valid (Network.strict_blocks valid level)⟩

theorem recurrence_exact {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (_levelN : N.LevelOne) (_levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (score : State v → State w → ℕ)
    (fixed : ∀ u z, score u z = recurrence G H score u z) :
    ∀ u z, (∃ tree, Optimal G H u z tree ∧ score u z = tree.leafCount) ∧
      (0 < score u z ↔ CommonLabel G H u z) := by
  have p := fixed_best validN validM hG hH fixed
  exact fun u z => ⟨p u z,p.positive hG.closed hH.closed⟩

theorem sparse_evaluation :
    ∃ C : ℕ, ∀ {n v w : ℕ} (N : Network n v) (M : Network n w),
      N.Valid → M.Valid → N.LevelOne → M.LevelOne →
      ∃ (G : Grammar n v) (H : Grammar n w) (P : SparseRows n v w) (tree : Tree n),
        G.Represents N ∧ H.Represents M ∧ P.Correct G H ∧
        Optimal G H (N.root, false) (M.root, false) tree ∧
        P.value (N.root, false) (M.root, false) = tree.leafCount ∧
        P.charges G H ≤ C * (n + supportSize G H) ∧
        P.storage ≤ C * (n + supportSize G H) := by
  refine ⟨9,?_⟩
  intro n v w N M vn vm n₁ n₂
  have ln := Network.strict_blocks vn n₁
  have lm := Network.strict_blocks vm n₂
  have g := Network.represents vn ln
  have h := Network.represents vm lm
  have ok := transcript_correct vn g h
  obtain ⟨t,m,e⟩ := best_exists vn g M.states (N.root,false) (M.root,false)
  exact ⟨_,_,transcript N.states M.states,t,g,h,ok,m,e,
    sparse_cost vn vm ln lm g h ok (fun _ => Finset.nodup_toList _)⟩

theorem height_bound {n v w : ℕ} (N : Network n v) (M : Network n w)
    (validN : N.Valid) (validM : M.Valid) (levelN : N.LevelOne) (levelM : M.LevelOne)
    (G : Grammar n v) (H : Grammar n w) (hG : G.Represents N) (hH : H.Represents M)
    (h₁ h₂ : ℕ) (shortN : N.HeightAtMost h₁) (shortM : M.HeightAtMost h₂) :
    supportSize G H ≤ 16 * n * (h₁ + 1) * (h₂ + 1) := by
  exact support_bound validN validM (Network.strict_blocks validN levelN)
    (Network.strict_blocks validM levelM) hG hH shortN shortM

end SparseMasn
