module
public import GalledPlanarity.Defs
public noncomputable section

namespace GalledPlanarity

theorem family_classes {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    let N := networkFrom G
    rooted N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N := by
  sorry

theorem full_subdivision {G : Graph} (hg : undirected G) : outer (subdivision G) ↔ cactus G := by
  sorry

theorem planar_upward {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (connectedPlanar (networkFrom G).graph ↔ outer G) ∧ (upward (networkFrom G) ↔ outer G) := by
  sorry

theorem return_cactus {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    connectedPlanar (returnGraph (networkFrom G)) ↔ cactus G := by
  sorry

theorem terminal_outer {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    (terminal (networkFrom G) ↔ linearForest G) ∧ (outer (networkFrom G).graph ↔ linearForest G) := by
  sorry

theorem binary_minor {G : Graph} (hg : undirected G) (hm : 2≤G.verts.card) :
    ∃ N : Network, binary N ∧ normal N ∧ temporal N ∧ treeBased N ∧ galled N ∧
      (∀ r ∈ N.graph.verts, 1<(ins N.graph r).card → outs N.graph r ⊆ N.leaves) ∧ minor (cone G) N.graph := by
  sorry

theorem padded_classes {D : Network} (hd : rooted D) : rooted (padded D) ∧ normal (padded D) ∧
    temporal (padded D) ∧ treeBased (padded D) ∧ (binary D → binary (padded D)) := by
  sorry

theorem padded_planarity {D : Network} (hd : rooted D) (hn : 2≤D.graph.verts.card) :
    (connectedPlanar (padded D).graph ↔ connectedPlanar D.graph) ∧ (upward (padded D) ↔ upward D) ∧
    (terminal (padded D) ↔ cactus D.graph) ∧ (outer (padded D).graph ↔ cactus D.graph) := by
  sorry

end GalledPlanarity
