module

public import SideProfiles.WitnessDefs

@[expose] public section

namespace SideProfilesChallenge
open SideProfiles

theorem sharp_rule (obstruction : HasForbidden) (witnesses : HasSharpWitnesses)
    (S : Set Profile) : sufficient S ↔ ∀ t ∈ S, ¬ forbidden t := by
  sorry

theorem two_ports_suffice (obstruction : HasForbidden) {n : ℕ} (hn : 2 ≤ n)
    (N : Network n) (h : ∀ U t, theta N U t → 2 ≤ t.2.1) : identifiable N := by
  sorry

theorem pairTwo_equal_matrices (i j : Fin 4) :
    pairTwoAGraph.dist (pairTwoALeaves i) (pairTwoALeaves j) =
      pairTwoBGraph.dist (pairTwoBLeaves i) (pairTwoBLeaves j) := by
  sorry

theorem pairThree_equal_matrices (i j : Fin 5) :
    pairThreeAGraph.dist (pairThreeALeaves i) (pairThreeALeaves j) =
      pairThreeBGraph.dist (pairThreeBLeaves i) (pairThreeBLeaves j) := by
  sorry

theorem six_equal_matrices (i j : Fin 6) :
    sixAGraph.dist (sixALeaves i) (sixALeaves j) =
      sixBGraph.dist (sixBLeaves i) (sixBLeaves j) := by
  sorry

theorem six_taxon_matrix (i j : Fin 6) :
    sixAGraph.dist (sixALeaves i) (sixALeaves j) =
      if i = j then 0 else if i.val / 2 = j.val / 2 then 3 else 8 := by
  sorry

theorem six_not_isomorphic : ¬ Nonempty (sixAGraph ≃g sixBGraph) := by
  sorry

end SideProfilesChallenge
