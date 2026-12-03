module
public import GalledPlanarity.Results
public noncomputable section

namespace GalledPlanarityChallenge
open GalledPlanarity Filter

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  exact GalledPlanarity.family_classes hg hm

theorem full_subdivision {G : Graph} (hg : undirected G) : outer (subdivision G) ↔ cactus G := by
  exact GalledPlanarity.full_subdivision hg

theorem planar_upward {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (connectedPlanar (networkFrom G).graph ↔ outer G) ∧ (upward (networkFrom G) ↔ outer G) := by
  exact GalledPlanarity.planar_upward hg hm

theorem return_cactus {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    connectedPlanar (returnGraph (networkFrom G)) ↔ cactus G := by
  exact GalledPlanarity.return_cactus hg hm

theorem terminal_outer {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (terminal (networkFrom G) ↔ linearForest G) ∧ (outer (networkFrom G).graph ↔ linearForest G) := by
  exact GalledPlanarity.terminal_outer hg hm

theorem binary_minor {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    ∃ N : Network, binary N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N ∧
      (∀ r ∈ N.graph.verts, 1<(ins N.graph r).card → outs N.graph r ⊆ N.leaves) ∧ minor (cone G) N.graph := by
  exact GalledPlanarity.binary_minor hg hm

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  exact GalledPlanarity.padded_classes hd

theorem padded_planarity {D : Network} (hd : rooted D) (hn : 2≤D.graph.verts.card) :
    (connectedPlanar (padded D).graph ↔ connectedPlanar D.graph) ∧ (upward (padded D) ↔ upward D) ∧
    (terminal (padded D) ↔ cactus D.graph) ∧ (outer (padded D).graph ↔ cactus D.graph) := by
  exact GalledPlanarity.padded_planarity hd hn

end GalledPlanarityChallenge
