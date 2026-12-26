import SuccinctGDL.Defs

set_option autoImplicit false

open SuccinctGDL

namespace SuccinctGDLChallenge

theorem constant_time_legality {n : ℕ} (G : Gene n) {S : Species}
    {label f : Fin n → Path} (u : Fin n) (hf : G.Reconciles S label f) :
    G.CanRaise f u ↔ u ∈ G.internal ∧ f u ≠ [] ∧
      (u = G.root ∨ f u ≠ f (G.parent u)) := by
  sorry

theorem local_cost_change {n : ℕ} (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (u : Fin n) :
    G.cost w (Gene.raised f u) - G.cost w f = G.increment w f u := by
  sorry

theorem legal_raise_preserves_reconciliation {n : ℕ} (G : Gene n) {S : Species}
    {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    G.Reconciles S label (Gene.raised f u) := by
  sorry

theorem weighted_increment_nonnegative {n : ℕ} (G : Gene n) (w : Fin n → ℕ) {S : Species}
    {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    0 ≤ G.increment w f u := by
  sorry

theorem unit_increment_bounds {n : ℕ} (G : Gene n) {S : Species}
    {label f : Fin n → Path} {u : Fin n}
    (hf : G.Reconciles S label f) (hu : G.CanRaise f u) :
    0 ≤ G.increment (fun _ => 1) f u ∧ G.increment (fun _ => 1) f u ≤ 2 := by
  sorry

theorem five_coordinate_index_repair {n : ℕ} (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (u : Fin n) (a : Path) :
    (G.scope u).card ≤ 5 ∧
    G.repairedKeys w f (Function.update f u a) u =
      G.key w (Function.update f u a) := by
  sorry

theorem exact_budget_successor {n : ℕ} (G : Gene n) (w : Fin n → ℕ)
    (f : Fin n → Path) (cursor : ℕ) (bound : ℤ) (v : Fin n) :
    firstEligible (G.key w f) cursor (bound - G.cost w f) = some v ↔
      (cursor ≤ v.val ∧ G.CanRaise f v ∧ G.cost w (Gene.raised f v) ≤ bound) ∧
      ∀ x, (cursor ≤ x.val ∧ G.CanRaise f x ∧
        G.cost w (Gene.raised f x) ≤ bound) → v ≤ x := by
  sorry

theorem zero_cost_termination {n : ℕ} (f : Fin n → Path) (u : Fin n) (hu : f u ≠ []) :
    Gene.potential (Gene.raised f u) + 1 = Gene.potential f := by
  sorry

theorem traversal_query_and_repair_counts (children : VisitForest) (h : children.Bounded) :
    let t := VisitForest.cons 0 children VisitForest.nil
    t.queries = 2 * t.nodes - 1 ∧ 2 * t.repairs ≤ 10 * (t.nodes - 1) := by
  sorry

end SuccinctGDLChallenge
