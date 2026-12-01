module
public import OverlapHybrid.Results
public noncomputable section

namespace OverlapHybridChallenge
open OverlapHybrid

theorem restriction_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) (Y : Finset ℕ) :
    (groupCodes P Y).card ≤ 2^k := by
  exact OverlapHybrid.restriction_cap h hf Y

theorem total_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    (uniqueCodes P).card ≤ (leafSets P).card * 2^k := by
  exact OverlapHybrid.total_cap h hf

theorem leafset_bound {P : Profile} (h : good P) :
    (leafSets P).card ≤ 2^(partialLabels P).card ∧ anchorMissing P ≤ (partialLabels P).card := by
  exact OverlapHybrid.leafset_bound h

theorem width_bound {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    WidthAtMost (displayVertices P) (displayArcs P) (P.length*(k+2)-1) := by
  exact OverlapHybrid.width_bound h hf

theorem edits_exact {P : Profile} {T : InputTree} {k : ℕ} (hp : good P)
    (hT : T ∈ P) (hn : 2 ≤ T.leaves.card) :
    Feasible P k ↔ ∃ r ≤ k, ∃ N, Edited P T r N ∧ ∀ t ∈ P, Displays N t := by
  exact OverlapHybrid.edits_exact hp hT hn

theorem fpt_masks_anchor : FPT (fun P k => k + (leafSets P).card + anchorMissing P) := by
  exact OverlapHybrid.fpt_masks_anchor

theorem fpt_missing : FPT (fun P k => k + (partialLabels P).card) := by
  exact OverlapHybrid.fpt_missing

theorem template_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  exact OverlapHybrid.template_iff hp

theorem fpt_tree_count : FPTBuild (fun P k => k + P.length) := by
  exact OverlapHybrid.fpt_tree_count

theorem fpt_mask_count : FPTBuild (fun P k => k + (leafSets P).card) := by
  exact OverlapHybrid.fpt_mask_count

theorem constructive_decides {p : Profile → ℕ → ℕ} (h : FPTBuild p) : FPT p := by
  exact OverlapHybrid.constructive_decides h

end OverlapHybridChallenge
