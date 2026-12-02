module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace GuideScores

inductive Guide (A : Type*)
  | leaf (value : A)
  | fork (left right : Guide A)

variable {A : Type*} [LinearOrder A]

def Guide.leaves : Guide A → Finset A
  | .leaf a => {a}
  | .fork left right => left.leaves ∪ right.leaves

def Guide.Valid : Guide A → Prop
  | .leaf _ => True
  | .fork left right => left.Valid ∧ right.Valid ∧ Disjoint left.leaves right.leaves

def Guide.representative : Guide A → A
  | .leaf a => a
  | .fork left right => min left.representative right.representative

def Guide.postorderPairs : Guide A → List (A × A)
  | .leaf _ => []
  | .fork left right =>
    left.postorderPairs ++ right.postorderPairs ++ [(left.representative, right.representative)]

def Guide.postorderClades : Guide A → List (Finset A)
  | .leaf _ => []
  | .fork left right => left.postorderClades ++ right.postorderClades ++ [left.leaves ∪ right.leaves]

structure ScoredPair (A : Type*) where
  endpoints : A × A
  score : ℤ

def Guide.scoredPairs (t : Guide A) : List (ScoredPair A) :=
  let pairs := t.postorderPairs
  pairs.zipIdx.map fun (endpoints, index) =>
    ⟨endpoints, (pairs.length : ℤ) - (index : ℤ)⟩

def singletonClusters (labels : Finset A) : Finset (Finset A) :=
  labels.image fun a => {a}

def component (clusters : Finset (Finset A)) (a : A) : Finset A :=
  (clusters.filter fun c => a ∈ c).biUnion id

def runPairs : Finset (Finset A) → List (A × A) → Finset (Finset A) × List (Finset A)
  | clusters, [] => (clusters, [])
  | clusters, (a, b) :: edges =>
    let u := component clusters a
    let v := component clusters b
    if u = v then
      runPairs clusters edges
    else
      let joined := u ∪ v
      let rest := runPairs (insert joined ((clusters.erase u).erase v)) edges
      (rest.1, joined :: rest.2)

def descendingPairs (scores : List (ScoredPair A)) : List (A × A) :=
  (scores.mergeSort fun a b => decide (b.score ≤ a.score)).map ScoredPair.endpoints

end GuideScores
-- END SHARED DEFINITIONS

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
