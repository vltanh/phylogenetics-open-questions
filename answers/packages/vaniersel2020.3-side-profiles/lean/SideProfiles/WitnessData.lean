module

public import SideProfiles.Witnesses

@[expose] public section

namespace SideProfiles

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/- Each edge list, taxon map and distance certificate uses the vertex order
   of the corresponding module construction in the manuscript. -/

def pairTwoALayers : Fin 4 → Fin 12 → ℕ :=
  ![![3, 1, 2, 2, 3, 0, 3, 4, 5, 5, 6, 6],
    ![3, 2, 1, 3, 2, 3, 0, 4, 5, 5, 6, 6],
    ![3, 5, 5, 4, 4, 6, 6, 2, 1, 2, 0, 3],
    ![3, 5, 5, 4, 4, 6, 6, 2, 2, 1, 3, 0]]

def pairTwoAPred : Fin 4 → Fin 12 → Fin 12 :=
  ![![3, 5, 1, 1, 2, 5, 2, 0, 7, 7, 8, 9],
    ![4, 2, 6, 1, 2, 1, 6, 0, 7, 7, 8, 9],
    ![7, 3, 4, 0, 0, 1, 2, 8, 10, 8, 10, 9],
    ![7, 3, 4, 0, 0, 1, 2, 9, 9, 11, 8, 11]]

theorem pairTwoA_dist (i j : Fin 4) :
    pairTwoAGraph.dist (pairTwoALeaves i) (pairTwoALeaves j) = pairTwoALayers i (pairTwoALeaves j) := by
  apply certify_matrix pairTwoAEdges pairTwoALeaves pairTwoALayers pairTwoAPred
  all_goals decide +kernel

def pairTwoBLayers : Fin 4 → Fin 12 → ℕ :=
  ![![2, 1, 2, 0, 3, 3, 5, 5, 4, 4, 6, 6],
    ![2, 2, 1, 3, 0, 3, 5, 5, 4, 4, 6, 6],
    ![4, 5, 5, 6, 6, 3, 1, 2, 2, 3, 0, 3],
    ![4, 5, 5, 6, 6, 3, 2, 1, 3, 2, 3, 0]]

def pairTwoBPred : Fin 4 → Fin 12 → Fin 12 :=
  ![![1, 3, 1, 3, 2, 0, 8, 9, 5, 5, 6, 7],
    ![2, 2, 4, 1, 4, 0, 8, 9, 5, 5, 6, 7],
    ![5, 0, 0, 1, 2, 8, 10, 6, 6, 7, 10, 7],
    ![5, 0, 0, 1, 2, 9, 7, 11, 6, 7, 6, 11]]

theorem pairTwoB_dist (i j : Fin 4) :
    pairTwoBGraph.dist (pairTwoBLeaves i) (pairTwoBLeaves j) = pairTwoBLayers i (pairTwoBLeaves j) := by
  apply certify_matrix pairTwoBEdges pairTwoBLeaves pairTwoBLayers pairTwoBPred
  all_goals decide +kernel

theorem pairTwo_equal_matrices (i j : Fin 4) :
    pairTwoAGraph.dist (pairTwoALeaves i) (pairTwoALeaves j) =
      pairTwoBGraph.dist (pairTwoBLeaves i) (pairTwoBLeaves j) := by
  rw [pairTwoA_dist, pairTwoB_dist]
  have h : ∀ x y : Fin 4, pairTwoALayers x (pairTwoALeaves y) =
      pairTwoBLayers x (pairTwoBLeaves y) := by decide +kernel
  exact h i j

def pairThreeALayers : Fin 5 → Fin 14 → ℕ :=
  ![![3, 1, 2, 3, 2, 3, 0, 3, 4, 4, 5, 5, 6, 6],
    ![4, 2, 1, 2, 3, 3, 3, 0, 3, 5, 6, 6, 7, 7],
    ![3, 3, 2, 1, 3, 2, 4, 3, 0, 4, 5, 5, 6, 6],
    ![3, 5, 6, 5, 4, 4, 6, 7, 6, 2, 1, 2, 0, 3],
    ![3, 5, 6, 5, 4, 4, 6, 7, 6, 2, 2, 1, 3, 0]]

def pairThreeAPred : Fin 5 → Fin 14 → Fin 14 :=
  ![![4, 6, 1, 2, 1, 4, 6, 2, 3, 0, 9, 9, 10, 11],
    ![4, 2, 7, 2, 1, 3, 1, 7, 3, 0, 9, 9, 10, 11],
    ![5, 2, 3, 8, 5, 3, 1, 2, 8, 0, 9, 9, 10, 11],
    ![9, 4, 1, 5, 0, 0, 1, 2, 3, 10, 12, 10, 12, 11],
    ![9, 4, 1, 5, 0, 0, 1, 2, 3, 11, 11, 13, 10, 13]]

theorem pairThreeA_dist (i j : Fin 5) :
    pairThreeAGraph.dist (pairThreeALeaves i) (pairThreeALeaves j) = pairThreeALayers i (pairThreeALeaves j) := by
  apply certify_matrix pairThreeAEdges pairThreeALeaves pairThreeALayers pairThreeAPred
  all_goals decide +kernel

def pairThreeBLayers : Fin 5 → Fin 14 → ℕ :=
  ![![2, 1, 2, 3, 0, 3, 4, 3, 5, 5, 4, 4, 6, 6],
    ![3, 2, 1, 2, 3, 0, 3, 4, 6, 6, 5, 5, 7, 7],
    ![2, 3, 2, 1, 4, 3, 0, 3, 5, 5, 4, 4, 6, 6],
    ![4, 5, 6, 5, 6, 7, 6, 3, 1, 2, 2, 3, 0, 3],
    ![4, 5, 6, 5, 6, 7, 6, 3, 2, 1, 3, 2, 3, 0]]

def pairThreeBPred : Fin 5 → Fin 14 → Fin 14 :=
  ![![1, 4, 1, 0, 4, 2, 3, 0, 10, 11, 7, 7, 8, 9],
    ![1, 2, 5, 2, 1, 5, 3, 0, 10, 11, 7, 7, 8, 9],
    ![3, 0, 3, 6, 1, 2, 6, 0, 10, 11, 7, 7, 8, 9],
    ![7, 0, 1, 0, 1, 2, 3, 10, 12, 8, 8, 9, 12, 9],
    ![7, 0, 1, 0, 1, 2, 3, 11, 9, 13, 8, 9, 8, 13]]

theorem pairThreeB_dist (i j : Fin 5) :
    pairThreeBGraph.dist (pairThreeBLeaves i) (pairThreeBLeaves j) = pairThreeBLayers i (pairThreeBLeaves j) := by
  apply certify_matrix pairThreeBEdges pairThreeBLeaves pairThreeBLayers pairThreeBPred
  all_goals decide +kernel

theorem pairThree_equal_matrices (i j : Fin 5) :
    pairThreeAGraph.dist (pairThreeALeaves i) (pairThreeALeaves j) =
      pairThreeBGraph.dist (pairThreeBLeaves i) (pairThreeBLeaves j) := by
  rw [pairThreeA_dist, pairThreeB_dist]
  have h : ∀ x y : Fin 5, pairThreeALayers x (pairThreeALeaves y) =
      pairThreeBLayers x (pairThreeBLeaves y) := by decide +kernel
  exact h i j

def sixALayers : Fin 6 → Fin 20 → ℕ :=
  ![![2, 1, 2, 0, 3, 6, 7, 7, 8, 8, 6, 7, 7, 8, 8, 4, 4, 3, 5, 5],
    ![2, 2, 1, 3, 0, 6, 7, 7, 8, 8, 6, 7, 7, 8, 8, 4, 4, 3, 5, 5],
    ![6, 7, 7, 8, 8, 2, 1, 2, 0, 3, 6, 7, 7, 8, 8, 4, 4, 5, 3, 5],
    ![6, 7, 7, 8, 8, 2, 2, 1, 3, 0, 6, 7, 7, 8, 8, 4, 4, 5, 3, 5],
    ![6, 7, 7, 8, 8, 6, 7, 7, 8, 8, 2, 1, 2, 0, 3, 4, 4, 5, 5, 3],
    ![6, 7, 7, 8, 8, 6, 7, 7, 8, 8, 2, 2, 1, 3, 0, 4, 4, 5, 5, 3]]

def sixAPred : Fin 6 → Fin 20 → Fin 20 :=
  ![![1, 3, 1, 3, 2, 18, 5, 5, 6, 7, 19, 10, 10, 11, 12, 17, 17, 0, 15, 15],
    ![2, 2, 4, 1, 4, 18, 5, 5, 6, 7, 19, 10, 10, 11, 12, 17, 17, 0, 15, 15],
    ![17, 0, 0, 1, 2, 6, 8, 6, 8, 7, 19, 10, 10, 11, 12, 18, 18, 15, 5, 15],
    ![17, 0, 0, 1, 2, 7, 7, 9, 6, 9, 19, 10, 10, 11, 12, 18, 18, 15, 5, 15],
    ![17, 0, 0, 1, 2, 18, 5, 5, 6, 7, 11, 13, 11, 13, 12, 19, 19, 15, 15, 10],
    ![17, 0, 0, 1, 2, 18, 5, 5, 6, 7, 12, 12, 14, 11, 14, 19, 19, 15, 15, 10]]

theorem sixA_dist (i j : Fin 6) :
    sixAGraph.dist (sixALeaves i) (sixALeaves j) = sixALayers i (sixALeaves j) := by
  apply certify_matrix sixAEdges sixALeaves sixALayers sixAPred
  all_goals decide +kernel

def sixBLayers : Fin 6 → Fin 22 → ℕ :=
  ![![3, 1, 2, 2, 3, 0, 3, 5, 7, 7, 6, 6, 8, 8, 5, 7, 7, 6, 6, 8, 8, 4],
    ![3, 2, 1, 3, 2, 3, 0, 5, 7, 7, 6, 6, 8, 8, 5, 7, 7, 6, 6, 8, 8, 4],
    ![5, 7, 7, 6, 6, 8, 8, 3, 1, 2, 2, 3, 0, 3, 5, 7, 7, 6, 6, 8, 8, 4],
    ![5, 7, 7, 6, 6, 8, 8, 3, 2, 1, 3, 2, 3, 0, 5, 7, 7, 6, 6, 8, 8, 4],
    ![5, 7, 7, 6, 6, 8, 8, 5, 7, 7, 6, 6, 8, 8, 3, 1, 2, 2, 3, 0, 3, 4],
    ![5, 7, 7, 6, 6, 8, 8, 5, 7, 7, 6, 6, 8, 8, 3, 2, 1, 3, 2, 3, 0, 4]]

def sixBPred : Fin 6 → Fin 22 → Fin 22 :=
  ![![3, 5, 1, 1, 2, 5, 2, 21, 10, 11, 7, 7, 8, 9, 21, 17, 18, 14, 14, 15, 16, 0],
    ![4, 2, 6, 1, 2, 1, 6, 21, 10, 11, 7, 7, 8, 9, 21, 17, 18, 14, 14, 15, 16, 0],
    ![21, 3, 4, 0, 0, 1, 2, 10, 12, 8, 8, 9, 12, 9, 21, 17, 18, 14, 14, 15, 16, 7],
    ![21, 3, 4, 0, 0, 1, 2, 11, 9, 13, 8, 9, 8, 13, 21, 17, 18, 14, 14, 15, 16, 7],
    ![21, 3, 4, 0, 0, 1, 2, 21, 10, 11, 7, 7, 8, 9, 17, 19, 15, 15, 16, 19, 16, 14],
    ![21, 3, 4, 0, 0, 1, 2, 21, 10, 11, 7, 7, 8, 9, 18, 16, 20, 15, 16, 15, 20, 14]]

theorem sixB_dist (i j : Fin 6) :
    sixBGraph.dist (sixBLeaves i) (sixBLeaves j) = sixBLayers i (sixBLeaves j) := by
  apply certify_matrix sixBEdges sixBLeaves sixBLayers sixBPred
  all_goals decide +kernel

theorem six_equal_matrices (i j : Fin 6) :
    sixAGraph.dist (sixALeaves i) (sixALeaves j) =
      sixBGraph.dist (sixBLeaves i) (sixBLeaves j) := by
  rw [sixA_dist, sixB_dist]
  have h : ∀ x y : Fin 6, sixALayers x (sixALeaves y) =
      sixBLayers x (sixBLeaves y) := by decide +kernel
  exact h i j

/-- The shortest-distance pattern of the six-taxon examples. -/
theorem six_taxon_matrix (i j : Fin 6) :
    sixAGraph.dist (sixALeaves i) (sixALeaves j) =
      if i = j then 0 else if i.val / 2 = j.val / 2 then 3 else 8 := by
  rw [sixA_dist]
  have h : ∀ x y : Fin 6, sixALayers x (sixALeaves y) =
      if x = y then 0 else if x.val / 2 = y.val / 2 then 3 else 8 := by decide +kernel
  exact h i j

/-- The six-taxon graphs have different vertex orders and hence are nonisomorphic. -/
theorem six_not_isomorphic : ¬ Nonempty (sixAGraph ≃g sixBGraph) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e.toEquiv
  simp at h

end SideProfiles
