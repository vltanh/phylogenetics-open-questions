module

public import HybridIndegree.Unknown

@[expose] public section

namespace HybridIndegree

/-- The assignment at each hybrid is either specified or recovered
using observed rows. The alternatives can differ across hybrids. -/
theorem mixed_inheritance {n : ℕ} (G : NormalNetwork n)
    (A A' : ParentLaw G.toNetwork) {w w' : Vertex n → ℝ}
    (hw : AdmissibleWeight G.toNetwork w) (hw' : AdmissibleWeight G.toNetwork w')
    (cert : ∀ h, 2 ≤ (G.parents h).card →
      (∀ p ∈ G.parents h, A.probability h p = A'.probability h p) ∨
        ∃ S : ObservationSystem G h, (S.matrix (treeAverageDistance G.toNetwork A w)).det ≠ 0)
    (hobs : ∀ x ∈ G.observed, ∀ y ∈ G.observed,
      treeAverageDistance G.toNetwork A w x y = treeAverageDistance G.toNetwork A' w' x y) :
    w = w' ∧ ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
  have same : ∀ h p, p ∈ G.parents h → A.probability h p = A'.probability h p := by
    intro h p hp
    have ne := Finset.card_pos.mpr (show (G.parents h).Nonempty from ⟨p, hp⟩)
    by_cases hh : 2 ≤ (G.parents h).card
    · rcases cert h hh with he | ⟨S, hs⟩
      · exact he p hp
      have he := S.recover_congr hobs
      have hs' : (S.matrix (treeAverageDistance G.toNetwork A' w')).det ≠ 0 := by
        rw [← S.matrix_congr hobs]
        exact hs
      rw [external_rows_recover_inheritance A hw hh S hs,
        external_rows_recover_inheritance A' hw' hh S hs'] at he
      exact congrFun he ⟨p, hp⟩
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (show (G.parents h).card = 1 by omega)
      have he : p = q := by simpa [hq] using hp
      rw [he, ParentLaw.singleton G.toNetwork A hq, ParentLaw.singleton G.toNetwork A' hq]
  refine ⟨?_, same⟩
  apply G.weights_identifiable A hw hw' (kernel_covariance _ _ _)
    ((kernel_covariance G.toNetwork A' w').change_parent_law (fun v p hp => (same v p hp).symm))
  intro i hi j hj
  rw [← treeAverageDistance_eq _ _ _ hw.root, ← treeAverageDistance_eq _ _ _ hw'.root]
  exact hobs i hi j hj

end HybridIndegree
