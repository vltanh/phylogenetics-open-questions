module

public import GuideScores.Model

@[expose] public section

namespace GuideScoresChallenge

open GuideScores

variable {A : Type*} [LinearOrder A]

theorem pair_count (t : Guide A) (ht : t.Valid) :
    t.scoredPairs.length = t.leaves.card - 1 := by
  sorry

theorem postorder_replay (t : Guide A) (ht : t.Valid) :
    runPairs (singletonClusters t.leaves) t.postorderPairs =
      ({t.leaves}, t.postorderClades) := by
  sorry

theorem ranked_replay (t : Guide A) (ht : t.Valid) (extra : List (ScoredPair A))
    (hextra : ∀ p ∈ extra,
      p.score ≤ 0 ∧ p.endpoints.1 ∈ t.leaves ∧ p.endpoints.2 ∈ t.leaves) :
    runPairs (singletonClusters t.leaves) (descendingPairs (t.scoredPairs ++ extra)) =
      ({t.leaves}, t.postorderClades) := by
  sorry

theorem pair_lower_bound (leaves : Finset A) (edges : List (A × A))
    (h : (runPairs (singletonClusters leaves) edges).1 = {leaves}) :
    leaves.card - 1 ≤ edges.length := by
  sorry

end GuideScoresChallenge
