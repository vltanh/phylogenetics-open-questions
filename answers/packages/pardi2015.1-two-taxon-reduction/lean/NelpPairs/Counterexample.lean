import NelpPairs.Spectrum

namespace NelpPairs

open scoped Classical

set_option maxHeartbeats 2500000

theorem display_rows (w : Mixed.Params) :
    ∀ b, ∃ N : Network 7 2, N.graph = Mixed.graph w b ∧ N.labels = Mixed.tips ∧
      FunnelFree N ∧ ∀ h p q, PairDisplay N 0 1 h p q ↔ Mixed.spectrum w h p q := by
  intro b
  refine ⟨Mixed.net w b, rfl, rfl, Mixed.canonical w b, ?_⟩
  cases b
  · exact Mixed.leftCodes w
  exact Mixed.rightCodes w

theorem mixed_pair (w : Mixed.Params) :
    ∃ N M : Network 7 2,
      N.graph = Mixed.graph w false ∧ M.graph = Mixed.graph w true ∧
      N.labels = Mixed.tips ∧ M.labels = Mixed.tips ∧
      FunnelFree N ∧ FunnelFree M ∧ Indistinguishable N M ∧ Nelp N ∧ ¬ Nelp M := by
  refine ⟨Mixed.net w false, Mixed.net w true, rfl, rfl, rfl, rfl,
    Mixed.canonical w false, Mixed.canonical w true, ?_,
    Mixed.separated w, Mixed.collides w⟩
  exact (two_indist _ _).mpr fun h p q =>
    (Mixed.leftCodes w h p q).trans (Mixed.rightCodes w h p q).symm

theorem small_counterexample :
    ∃ N M : Network 7 2, FunnelFree N ∧ FunnelFree M ∧ Indistinguishable N M ∧
      Nelp N ∧ ¬ Nelp M ∧
      (∀ u v, (N.graph.weights u v).card ≤ 1) ∧
      (M.graph.weights 0 1 = {1,2}) ∧
      (∀ u v, (u,v) ≠ (0,1) → (M.graph.weights u v).card ≤ 1) ∧
      (∀ u v l, l ∈ N.graph.weights u v ∨ l ∈ M.graph.weights u v → l = 1 ∨ l = 2) := by
  let w : Mixed.Params := ⟨1,1,1,1,1,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num⟩
  obtain ⟨N,M,hN,hM,_,_,f,g,i,a,c⟩ := mixed_pair w
  refine ⟨N,M,f,g,i,a,c,?_⟩
  rw [hN,hM]
  refine ⟨?_,?_,?_,?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [Mixed.graph, Mixed.steps, w]
  · norm_num [Mixed.graph, Mixed.steps, w]
  · intro u v
    fin_cases u <;> fin_cases v <;> norm_num [Mixed.graph, Mixed.steps, w]
  · intro u v l h
    simp [Mixed.weight, Mixed.steps, w] at h
    rcases h with h|h <;> grind

end NelpPairs
