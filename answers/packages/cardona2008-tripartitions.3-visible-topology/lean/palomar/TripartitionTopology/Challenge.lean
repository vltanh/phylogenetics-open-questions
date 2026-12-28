module

public import TripartitionTopology.Model

@[expose] public section

namespace TripartitionTopology

open Finset
open scoped Classical

theorem visible_order_formulas {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u ≠ N.profile v) :
    (N.Reaches u v ↔
      N.cluster v ⊂ N.cluster u ∨
        (N.cluster v = N.cluster u ∧ N.strictCluster v ⊂ N.strictCluster u)) ∧
    (N.Dominates u v ↔
      N.strictCluster v ⊂ N.strictCluster u ∨
        (N.strictCluster v = N.strictCluster u ∧ N.cluster v ⊂ N.cluster u)) := by
  sorry

theorem visible_class_convex_chains {n : ℕ} (N : Network n) (hN : N.Valid)
    (u v : N.Vertex) (hu : N.Visible u) (hv : N.Visible v)
    (hkey : N.profile u = N.profile v) :
    (N.Reaches u v ∨ N.Reaches v u) ∧
    (N.Reaches u v ↔ N.Dominates u v) ∧
    ∀ w, N.Visible w → N.Reaches u w → N.Reaches w v →
      N.profile w = N.profile u := by
  sorry

theorem arc_sets_iff_quotient_iso {n : ℕ} (hn : 0 < n)
    (N M : Network n) (hN : N.Valid) (hM : M.Valid) :
    N.arcSupport = M.arcSupport ↔
      ∃ f : N.VisibleClass ≃ M.VisibleClass, IsQuotientIso N M f := by
  sorry

theorem arc_multisets_iff_weighted_quotient_iso {n : ℕ} (hn : 0 < n)
    (N M : Network n) (hN : N.Valid) (hM : M.Valid) :
    N.arcWeight = M.arcWeight ↔
      ∃ f : N.VisibleClass ≃ M.VisibleClass, IsWeightedQuotientIso N M f := by
  sorry

end TripartitionTopology
