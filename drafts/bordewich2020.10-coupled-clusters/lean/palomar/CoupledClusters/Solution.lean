module
public import CoupledClusters.Results
public noncomputable section

namespace CoupledClustersChallenge
open CoupledClusters

theorem domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  exact CoupledClusters.domination hp

theorem cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  exact CoupledClusters.cluster_relaxation hp h

theorem host_bound {P : Profile} {k : ℕ} (hp : good P) (h : SeparatelyFeasible P k) :
    ∃ H, ValidHost P k H ∧ WidthAtMost (hostVertices P H) (hostEdges P H)
      (2^k*(k+2)-1+(coupled P).card) := by
  exact CoupledClusters.host_bound hp h

theorem assembly_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  exact CoupledClusters.assembly_iff hp

theorem fpt_couplings : FPTBuild (fun P k => k + (coupled P).card) := by
  exact CoupledClusters.fpt_couplings

theorem fpt_selected_width :
    ∃ select : Profile → ℕ → Host,
      (∀ P k, good P → SeparatelyFeasible P k → ValidHost P k (select P k) ∧
        width P (select P k) ≤ 2^k*(k+2)-1+(coupled P).card) ∧
      FPTBuild (fun P k => k + width P (select P k)) := by
  exact CoupledClusters.fpt_selected_width

theorem anchor_cap {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    (anchors P).card ≤ 2^k := by
  exact CoupledClusters.anchor_cap hp h

theorem fpt_anchors : FPTOn (fun P k => 2^k-1 ≤ (anchors P).card) := by
  exact CoupledClusters.fpt_anchors

end CoupledClustersChallenge
