module
public import OverlapHybrid.Defs
public noncomputable section

namespace OverlapHybrid

theorem restriction_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) (Y : Finset ℕ) :
    (groupCodes P Y).card ≤ 2^k := by
  -- Each choice of one incoming edge per reticulation induces one restriction to Y.
  sorry

theorem total_cap {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    (uniqueCodes P).card ≤ (leafSets P).card * 2^k := by
  -- Partition the codes by their leaf sets and apply restriction_cap to each part.
  sorry

theorem leafset_bound {P : Profile} (h : good P) :
    (leafSets P).card ≤ 2^(partialLabels P).card ∧ anchorMissing P ≤ (partialLabels P).card := by
  -- Intersect the distinct sets with the exceptional labels to get an injection.
  sorry

theorem width_bound {P : Profile} {k : ℕ} (h : good P) (hf : Feasible P k) :
    WidthAtMost (displayVertices P) (displayArcs P) (P.length*(k+2)-1) := by
  -- Replicate a network bag decomposition. Contract private embedding paths.
  sorry

theorem edits_exact {P : Profile} {T : InputTree} {k : ℕ} (hp : good P)
    (hT : T ∈ P) (hn : 2 ≤ T.leaves.card) :
    Feasible P k ↔ ∃ r ≤ k, ∃ N, Edited P T r N ∧ ∀ t ∈ P, Displays N t := by
  -- Relabel an embedding. At most 2(a+r) extra vertices can subdivide reference edges.
  sorry

theorem fpt_masks_anchor : FPT (fun P k => k + (leafSets P).card + anchorMissing P) := by
  -- Use the parameter-bounded edit-and-switch formula and the width-cap pretest.
  sorry

theorem fpt_missing : FPT (fun P k => k + (partialLabels P).card) := by
  -- Apply the preceding uniform algorithm with p ≤ 2^ell and a ≤ ell.
  sorry

theorem template_iff {P : Profile} {k : ℕ} (hp : good P) :
    Feasible P k ↔ ∃ K, K.rank ≤ k ∧ TemplateOK P K := by
  -- Cut incoming reticulation arcs; contract observed child clusters, run BUILD and graft.
  sorry

theorem fpt_tree_count : FPTBuild (fun P k => k + P.length) := by
  -- Enumerate templates and switches, select a home partition by MSO, then run BUILD.
  sorry

theorem fpt_mask_count : FPTBuild (fun P k => k + (leafSets P).card) := by
  -- The per-mask cap bounds the deduplicated tree count before component search.
  sorry

theorem constructive_decides {p : Profile → ℕ → ℕ} (h : FPTBuild p) : FPT p := by
  obtain ⟨M,f,c,hM,hf,hr⟩ := h
  refine ⟨M,f,c,hM,hf,?_⟩
  intro P k hP
  obtain ⟨a,o,hs,ha,_⟩ := hr P k hP
  exact ⟨a,o,hs,ha⟩

end OverlapHybrid
