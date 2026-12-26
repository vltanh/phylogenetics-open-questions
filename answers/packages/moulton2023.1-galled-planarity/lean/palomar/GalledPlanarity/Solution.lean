module

public import GalledPlanarity.Results

@[expose] public noncomputable section

namespace GalledPlanarityChallenge
open GalledPlanarity Finset

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2 ≤ G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N :=
  GalledPlanarity.family_classes hg hm

theorem treechild_support (N : Network) (root : rooted N)
    (treeChild : ∀ v ∈ N.graph.verts, (outs N.graph v).Nonempty →
      ∃ w ∈ outs N.graph v, (ins N.graph w).card = 1) : treeBased N :=
  GalledPlanarity.treechild_support N root treeChild

theorem cone_minor (G : Graph) (validG : valid G) (vertices : G.verts.Nonempty) :
    minor (cone G) (networkFrom G).graph :=
  GalledPlanarity.cone_minor G validG vertices

theorem padded_minor (D : Network) : minor D.graph (padded D).graph :=
  GalledPlanarity.padded_minor D

theorem padded_acyclic {D : Network} (hD : acyclic D.graph) : acyclic (padded D).graph :=
  GalledPlanarity.padded_acyclic hD

end GalledPlanarityChallenge
