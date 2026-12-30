module

public import PairwiseBlob.SlideDefs
public import PairwiseBlob.Graph

@[expose] public section

namespace PairwiseBlob

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem joint_graph_certificate :
    (∀ e ∈ edgeSet jointEdges, jointRank e.1 < jointRank e.2) ∧
    indegree (edgeSet jointEdges) 4 = 0 ∧ outdegree (edgeSet jointEdges) 4 = 2 ∧
    (∀ v : Vertex, v.val < 4 → indegree (edgeSet jointEdges) v = 1 ∧
      outdegree (edgeSet jointEdges) v = 0) ∧
    (∀ v : Vertex, v = 5 ∨ v = 6 → indegree (edgeSet jointEdges) v = 1 ∧
      outdegree (edgeSet jointEdges) v = 2) ∧
    indegree (edgeSet jointEdges) 7 = 2 ∧ outdegree (edgeSet jointEdges) 7 = 2 ∧
    indegree (edgeSet jointEdges) 8 = 1 ∧ outdegree (edgeSet jointEdges) 8 = 1 ∧
    connectedByCuts (edgeSet jointEdges) ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet jointEdges) S) ∧
    connectedByCuts (switchedEdges jointEdges 5) ∧
    connectedByCuts (switchedEdges jointEdges 4) ∧
    (switchedEdges jointEdges 5).card = 8 ∧ (switchedEdges jointEdges 4).card = 8 := by
  unfold connectedByCuts nontrivialBridgeSide
  repeat' apply And.intro
  all_goals decide +kernel

theorem joint_path_certificates :
    goodPairPaths jointEdges 5 jointPathsL jointVerticesL ∧
    goodPairPaths jointEdges 4 jointPathsR jointVerticesR ∧
    goodRootPaths jointEdges 5 jointRootPathsL jointRootVerticesL ∧
    goodRootPaths jointEdges 4 jointRootPathsR jointRootVerticesR := by
  unfold goodPairPaths goodRootPaths
  decide +kernel

theorem linked_from_triangle (t : Parameters) (ht : positive t) :
    ∃ j, positive j ∧ linked t j := by
  refine ⟨![t 0/2, t 1, t 2, t 3, t 4+t 6, t 5+t 6, t 0/2, t 7, t 8], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> first | apply ht | exact add_pos (ht _) (ht _)
  simp [linked]

theorem linked_from_joint (j : Parameters) (hj : positive j) :
    ∃ t, positive t ∧ linked t j := by
  let s := min (j 4) (j 5)/2
  have hs : 0 < s := half_pos (lt_min (hj _) (hj _))
  have h₄ : s < j 4 := (half_lt_self (lt_min (hj _) (hj _))).trans_le (min_le_left _ _)
  have h₅ : s < j 5 := (half_lt_self (lt_min (hj _) (hj _))).trans_le (min_le_right _ _)
  refine ⟨![j 0+j 6, j 1, j 2, j 3, j 4-s, j 5-s, s, j 7, j 8], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;>
      first | apply hj | exact hs | exact h₄ | exact h₅ | exact add_pos (hj _) (hj _)
  simp [linked]

theorem linked_distances (t j : Parameters) (h : linked t j) (i : Fin 6) :
    pathLength t (trianglePathsL i) = pathLength j (jointPathsL i) ∧
    pathLength t (trianglePathsR i) = pathLength j (jointPathsR i) := by
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₇,e₈⟩ := h
  fin_cases i <;>
    simp [pathLength, trianglePathsL, trianglePathsR, jointPathsL, jointPathsR,
      e₀, e₁, e₂, e₃, e₄, e₅, e₇, e₈] <;> (try constructor) <;> ring

theorem linked_profiles (t j : Parameters) (h : linked t j) (f : Finset (Fin 4) → ℝ) :
    profile t triangleRootPathsL 5 f = profile j jointRootPathsL 5 f ∧
    profile t triangleRootPathsR 4 f = profile j jointRootPathsR 4 f := by
  have h₁ : ∀ i, descendants triangleRootPathsL i =
      ![{0,1,3},{2},{1},{2},{0,3},∅,{0,3},{0},{3}] i := by decide
  have h₂ : ∀ i, descendants jointRootPathsL i =
      ![{0,1,3},{2},{1},{2},{0,3},∅,{0,1,3},{0},{3}] i := by decide
  have h₃ : ∀ i, descendants triangleRootPathsR i =
      ![{1},{0,2,3},{1},{2},∅,{0,3},{0,3},{0},{3}] i := by decide
  have h₄ : ∀ i, descendants jointRootPathsR i =
      ![{1},{0,2,3},{1},{2},∅,{0,3},{1},{0},{3}] i := by decide
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅,e₇,e₈⟩ := h
  simp [profile, Fin.sum_univ_succ, h₁, h₂, h₃, h₄, e₀, e₁, e₂, e₃, e₄, e₅, e₇, e₈]
  constructor <;> ring

end PairwiseBlob
