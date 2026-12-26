module
public import CoupledClusters.Width
public import CoupledClusters.Anchors
public noncomputable section

namespace CoupledClustersChallenge
open CoupledClusters Finset
open scoped Classical

theorem domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  exact CoupledClusters.domination hp

theorem cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  exact CoupledClusters.cluster_relaxation hp h

theorem rank_eq_indegree_two {N : Graph} {X : Finset ℕ} (h : net N X) :
    rank N = (N.vertices.filter (fun v => (pre N.arcs v).card = 2)).card := by
  exact CoupledClusters.rank_eq_indegree_two h

theorem switching_count {N : Graph} {X : Finset ℕ} (h : net N X) :
    (N.arcs.powerset.filter (switching N)).card ≤ 2 ^ rank N := by
  exact CoupledClusters.switching_count h

theorem width_copied {verts : Finset V} {arcs : Finset Arc} {w q : ℕ} (positive : 0 < q)
    (decomp : WidthAtMost verts arcs w) :
    WidthAtMost (copiedVertices q verts) (copiedArcs q arcs) (q * (w + 1) - 1) := by
  exact CoupledClusters.width_copied positive decomp

theorem width_add_requirements {verts special : Finset V} {arcs added : Finset Arc} {w : ℕ}
    (decomp : WidthAtMost verts arcs w)
    (ends : ∀ e ∈ added, e.1 ∈ special ∧ e.2 ∈ verts) :
    WidthAtMost (verts ∪ special) (arcs ∪ added) (w + special.card) := by
  exact CoupledClusters.width_add_requirements decomp ends

theorem anchor_cap_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    (anchors P).card ≤ 2 ^ k := by
  exact CoupledClusters.anchor_cap_of h cap

theorem residual_common_switching_of {P : Profile} {k : ℕ} (h : Feasible P k)
    (near : 2 ^ k - 1 ≤ (anchors P).card)
    (cap : ∀ N, net N P.taxa → ∀ A, switching N A →
      (clades N A P.taxa).card ≤ P.taxa.card - 2) :
    ∃ (N : Graph) (T : Row), net N P.taxa ∧ rank N ≤ k ∧
      (∀ t ∈ P.rows, Displays N P.taxa t) ∧
      (∀ t ∈ P.rows, (∀ u ∈ anchors P, ¬ t ⊆ u) → t ⊆ T) ∧
      (T = ∅ ∨ T ∈ switchedFamilies N P.taxa) := by
  exact CoupledClusters.residual_common_switching_of h near cap

end CoupledClustersChallenge
