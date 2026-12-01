module
public import CoupledClusters.Defs
public noncomputable section

namespace CoupledClusters

theorem domination {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ Feasible { P with rows := maximalRows P } k := by
  sorry

theorem cluster_relaxation {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    SeparatelyFeasible P k := by
  sorry

theorem host_bound {P : Profile} {k : ℕ} (hp : good P) (h : SeparatelyFeasible P k) :
    ∃ H, ValidHost P k H ∧ WidthAtMost (hostVertices P H) (hostEdges P H)
      (2^k*(k+2)-1+(coupled P).card) := by
  sorry

theorem assembly_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  sorry

theorem fpt_couplings : FPTBuild (fun P k => k + (coupled P).card) := by
  sorry

theorem fpt_selected_width :
    ∃ select : Profile → ℕ → Host,
      (∀ P k, good P → SeparatelyFeasible P k → ValidHost P k (select P k) ∧
        width P (select P k) ≤ 2^k*(k+2)-1+(coupled P).card) ∧
      FPTBuild (fun P k => k + width P (select P k)) := by
  sorry

theorem anchor_cap {P : Profile} {k : ℕ} (hp : good P) (h : Feasible P k) :
    (anchors P).card ≤ 2^k := by
  sorry

theorem fpt_anchors : FPTOn (fun P k => 2^k-1 ≤ (anchors P).card) := by
  sorry

end CoupledClusters
