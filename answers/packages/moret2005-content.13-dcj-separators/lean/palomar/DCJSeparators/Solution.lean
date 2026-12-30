import DCJSeparators.Main

open scoped BigOperators

open DCJSeparators

namespace DCJSeparatorsChallenge

theorem dcjProjection {E : Type} [Fintype E] [DecidableEq E]
    (fixed : Finset E) (spec : Matching (↥fixed)) :
    ∃ (project : Matching E → Matching (Remaining fixed))
      (insert : Matching (Remaining fixed) → Matching E),
      (∀ A B, distance (project A) (project B) ≤ distance A B) ∧
      (∀ A, Agrees spec A → SameAfterDeletion fixed A (project A)) ∧
      (∀ A, Agrees spec (insert A) ∧ SameAfterDeletion fixed (insert A) A ∧
        project (insert A) = A) ∧
      (∀ A B, distance (insert A) (insert B) = distance A B) := by
  apply DCJSeparators.dcjProjection
  all_goals assumption

theorem commonBlocks {E V : Type} [Fintype E] [DecidableEq E]
    (fixed : Finset E) (spec : Matching (↥fixed)) (edges : Finset (V × V))
    (prescribed : V → Option (Matching E))
    (h : ∀ v A, prescribed v = some A → Agrees spec A) :
    ∃ project : Matching E → Matching (Remaining fixed),
      optimal edges prescribed = optimal edges (fun v => (prescribed v).map project) := by
  apply DCJSeparators.commonBlocks
  all_goals assumption

theorem budgetBounds {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (edges : Finset (V × V)) (hconn : EdgeConnected edges)
    (genomes : V → Matching E) (observed : Finset (Matching E))
    (root : Matching E) (hroot : root ∈ observed)
    (hobs : ∀ A ∈ observed, ∃ v, genomes v = A)
    (K : ℕ) (hk : score edges genomes ≤ K) :
    (active root observed).card ≤ 4 * K ∧ observed.card ≤ K + 1 := by
  exact DCJSeparators.budgetBounds edges hconn genomes observed root hroot hobs K hk

theorem steinerEquivalence {E : Type} [Fintype E] [DecidableEq E]
    (observed : Finset (Matching E)) (h : observed.Nonempty) :
    steinerBest observed = topologyBest observed := by
  apply DCJSeparators.steinerEquivalence
  all_goals assumption

theorem exactComposition {I W M : Type} [Fintype I] [DecidableEq W] [Nonempty M]
    (rows : RegionRows I W M)
    (hallowed : ∃ assignment : W → M, ∀ w, rows.allowed w (assignment w))
    (hrows : ∀ (assignment : W → M) i, (∀ w, rows.allowed w (assignment w)) →
      ∃ x : rows.Label i,
      ∀ w ∈ rows.boundary i, rows.atBoundary i x w = assignment w) :
    joinedBest rows = sInf {v : ℕ | ∃ assignment : W → M,
      (∀ w, rows.allowed w (assignment w)) ∧ v = ∑ i : I, localBest rows assignment i} := by
  apply DCJSeparators.exactComposition
  all_goals assumption

theorem separatorConflict {E : Type} [Fintype E] [DecidableEq E]
    (A B : Matching E) (h : DCJ A B) :
    sInf {k : ℕ | ∃ M : Matching E, k = distance A M + distance B M} = 1 ∧
    sInf {k : ℕ | ∃ M : Matching E, k = distance A M} = 0 ∧
    sInf {k : ℕ | ∃ M : Matching E, k = distance B M} = 0 := by
  apply DCJSeparators.separatorConflict
  all_goals assumption

end DCJSeparatorsChallenge
