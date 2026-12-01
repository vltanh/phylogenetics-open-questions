module

public import PairwiseBlob.Defs

@[expose] public section

namespace PairwiseBlob

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Theorem 2.1(a): literal graph and bridge certificates. -/
theorem cycle_graph_certificate :
    binaryDAG (edgeSet cycleEdges) 8 cycleRank ∧
    connectedByCuts (edgeSet cycleEdges) ∧
    (edgeSet cycleEdges).card = 9 ∧
    (∀ S, ¬nontrivialBridgeSide (edgeSet cycleEdges) S) ∧
    connectedByCuts (switchedEdges cycleEdges 7) ∧
    connectedByCuts (switchedEdges cycleEdges 5) ∧
    (switchedEdges cycleEdges 7).card = 8 ∧
    (switchedEdges cycleEdges 5).card = 8 := by
  unfold binaryDAG connectedByCuts nontrivialBridgeSide
  repeat' apply And.intro
  all_goals decide +kernel

/-- Theorem 2.1(b): the AD-side is separated by the bridge H--W. -/
theorem triangle_graph_certificate :
    binaryDAG (edgeSet triangleEdges) 7 triangleRank ∧
    connectedByCuts (edgeSet triangleEdges) ∧
    (edgeSet triangleEdges).card = 9 ∧
    nontrivialBridgeSide (edgeSet triangleEdges) {0,3,8} ∧
    boundary (edgeSet triangleEdges) {0,3,8} = {(7,8)} ∧
    connectedByCuts (switchedEdges triangleEdges 5) ∧
    connectedByCuts (switchedEdges triangleEdges 4) ∧
    (switchedEdges triangleEdges 5).card = 8 ∧
    (switchedEdges triangleEdges 4).card = 8 := by
  unfold binaryDAG connectedByCuts nontrivialBridgeSide
  repeat' apply And.intro
  all_goals decide +kernel

/-- Theorem 2.2: each literal path is a simple path between the indicated taxa
in the appropriate displayed switching. -/
theorem literal_path_certificates :
    goodPairPaths cycleEdges 7 cyclePathsL cycleVerticesL ∧
    goodPairPaths cycleEdges 5 cyclePathsR cycleVerticesR ∧
    goodPairPaths triangleEdges 5 trianglePathsL triangleVerticesL ∧
    goodPairPaths triangleEdges 4 trianglePathsR triangleVerticesR := by
  unfold goodPairPaths
  decide +kernel

/-- Theorem 2.3(a): all six cycle correlations are computed from literal paths. -/
theorem cycle_paths_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    pathKernel (cycleWeights r₁ r₂ x z w a b c d) γ cyclePathsL cyclePathsR =
      cycleKernel x (r₁*r₂) z w γ a b c d := by
  funext i
  fin_cases i <;>
    simp [pathKernel, pathProduct, cycleWeights, cyclePathsL, cyclePathsR, cycleKernel] <;> ring

/-- Theorem 2.3(b): all six triangle correlations are computed from literal paths. -/
theorem triangle_paths_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    pathKernel (triangleWeights r₁ r₂ u v s a b c d) γ trianglePathsL trianglePathsR =
      triangleKernel (r₁*r₂) u v s γ a b c d := by
  funext i
  fin_cases i <;>
    simp [pathKernel, pathProduct, triangleWeights, trianglePathsL, trianglePathsR,
      triangleKernel, triangleReduced, armB, armC] <;> ring

/-- Theorem 2.2 (root paths): literal root-to-leaf paths used by the character formula. -/
theorem literal_root_path_certificates :
    goodRootPaths cycleEdges 7 cycleRootPathsL cycleRootVerticesL ∧
    goodRootPaths cycleEdges 5 cycleRootPathsR cycleRootVerticesR ∧
    goodRootPaths triangleEdges 5 triangleRootPathsL triangleRootVerticesL ∧
    goodRootPaths triangleEdges 4 triangleRootPathsR triangleRootVerticesR := by
  unfold goodRootPaths
  decide +kernel

/-- Theorem 2.4(a): the fourth cycle coefficient is evaluated on literal paths. -/
theorem cycle_parity_evaluate (r₁ r₂ x z w γ a b c d : ℝ) :
    parityMixture (cycleWeights r₁ r₂ x z w a b c d) γ cycleRootPathsL cycleRootPathsR =
      cycleFourth x (r₁*r₂) z w γ a b c d := by
  simp [parityMixture,parityProduct,Fin.prod_univ_succ,Fin.sum_univ_succ,
    cycleWeights,cycleRootPathsL,cycleRootPathsR,cycleFourth]
  <;> ring

/-- Theorem 2.4(b): the fourth triangle coefficient is evaluated on literal paths. -/
theorem triangle_parity_evaluate (r₁ r₂ u v s γ a b c d : ℝ) :
    parityMixture (triangleWeights r₁ r₂ u v s a b c d) γ
        triangleRootPathsL triangleRootPathsR = triangleFourth (r₁*r₂) a b c d := by
  simp [parityMixture,parityProduct,Fin.prod_univ_succ,Fin.sum_univ_succ,
    triangleWeights,triangleRootPathsL,triangleRootPathsR,triangleFourth]
  <;> ring

end PairwiseBlob
