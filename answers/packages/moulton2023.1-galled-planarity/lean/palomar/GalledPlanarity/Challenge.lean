module

public import GalledPlanarity.Defs

@[expose] public noncomputable section

namespace GalledPlanarityChallenge
open GalledPlanarity Finset

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2 ≤ G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  sorry

theorem treechild_support (N : Network) (root : rooted N)
    (treeChild : ∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty →
      ∃ w ∈ outs N.graph v, (ins N.graph w).card = 1) : treeBased N := by
  sorry

theorem cone_minor (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    minor (cone G) (networkFrom G).graph := by
  sorry

theorem padded_minor (D : Network) : minor D.graph (padded D).graph := by
  sorry

theorem padded_acyclic {D : Network} (hD : acyclic D.graph) : acyclic (padded D).graph := by
  sorry

end GalledPlanarityChallenge
