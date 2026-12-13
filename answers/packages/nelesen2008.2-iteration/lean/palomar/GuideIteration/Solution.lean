module

public import GuideIteration.Main

@[expose] public section

namespace GuideIterationChallenge

open GuideIteration

/-- Theorem 1, affine step: score and projected alignment on every guide with the cherry. -/
theorem affine_invariant {k : ℕ} (T : Tree k) (hT : cherry T)
    (g₀ gₑ m : ℝ) (h₀ : 0 ≤ g₀) (hₑ : 0 ≤ gₑ) (hm : 0 < m) (hg : 2*m < g₀+gₑ) :
    (∃ labels a,
      «matches» T labels (projectEdges T a) ∧
      cost g₀ gₑ m (projectEdges T a) = g₀+gₑ+2*m ∧
      projectLeaves a = wrongAlignment k) ∧
    (∀ labels a, «matches» T labels a → g₀+gₑ+2*m ≤ cost g₀ gₑ m a) ∧
    (∀ labels a, «matches» T labels (projectEdges T a) →
      cost g₀ gₑ m (projectEdges T a) = g₀+gₑ+2*m →
      projectLeaves a = wrongAlignment k) := by
  exact GuideIteration.affine_invariant T hT g₀ gₑ m h₀ hₑ hm hg

/-- Theorem 1, likelihood step: uniform upper bound outside the invariant family. -/
theorem no_cherry_bound {k : ℕ} (T : Tree k) (hT : ¬ cherry T)
    (q : Edge k → ℝ) (hq : boundedFit q) :
    scaledLikelihood T q (wrongAlignment k) ≤ 702464 := by
  exact GuideIteration.no_cherry_bound T hT q hq

/-- Theorem 1, starting pair and positive substitution and loss probability. -/
theorem near_perfect_start (k : ℕ) :
    ∃ truth guide : Tree k, ¬ cherry truth ∧ cherry guide ∧ missing truth guide = 1 ∧
      (∃ q : Edge k → ℝ, interiorFit q ∧ 733440 < scaledLikelihood guide q (wrongAlignment k)) ∧
      (∀ q : Edge k → ℝ, interiorFit q → ∀ r : Taxon k → ℝ,
        (∀ i, 0 < r i ∧ r i < 1) →
        0 < ((wrongAlignment k).map (terminalLossMass truth q r)).prod) := by
  exact GuideIteration.near_perfect_start k

/-- Theorem 1, outer iteration with the certified likelihood tolerance. -/
theorem preserves_wrong_cherry {k : ℕ} (trees : ℕ → Tree k)
    (a : ℕ → List (Column k)) (h₀ : cherry (trees 0))
    (align : ∀ j, cherry (trees j) → a j = wrongAlignment k)
    (fit : ∀ j, ∃ q : Edge k → ℝ, boundedFit q ∧
      702464 < scaledLikelihood (trees (j+1)) q (a j)) :
    ∀ j, cherry (trees j) ∧ a j = wrongAlignment k := by
  exact GuideIteration.preserves_wrong_cherry trees a h₀ align fit

/-- Proposition 2, accepted integer-score changes starting from length-bounded labels. -/
theorem accepted_updates_bound (k L steps : ℕ) (score : Fin (steps + 1) → ℕ)
    (initial : score 0 ≤ iterationBound k L)
    (decrease : ∀ i : Fin steps, score i.succ < score i.castSucc) :
    steps ≤ iterationBound k L := by
  exact GuideIteration.accepted_updates_bound k L steps score initial decrease

/-- Proposition 2, current sequence lengths under the accepted score budget. -/
theorem current_label_length_bound {k L : ℕ} (T : Tree k) (labels : Vertex k → Word)
    (a : EdgeAlignment k) (valid : validEdges T labels a)
    (leaves : ∀ i, (labels (leaf i)).length ≤ L)
    (budget : cost 4 1 2 a ≤ (iterationBound k L : ℝ)) :
    ∀ u, (labels u).length ≤ L + iterationBound k L := by
  exact GuideIteration.current_label_length_bound T labels a valid leaves budget

end GuideIterationChallenge
