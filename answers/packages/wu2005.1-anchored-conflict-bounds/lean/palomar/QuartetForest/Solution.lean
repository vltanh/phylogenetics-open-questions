import QuartetForest.Defs

open scoped BigOperators Classical ENNReal

namespace QuartetForest

theorem forest_value_from_messages {q p : ℕ} (F : PanelSystem q p)
    (hforest : F.graph.IsAcyclic) (c : Fin q → State → Cost)
    (rootOf : Fin q → Fin q) (hr : F.IsComponentRootMap rootOf) :
    F.optimum c = ∑ u ∈ roots rootOf, F.localMin c u := by
  sorry

theorem forest_pins_from_messages {q p : ℕ} (F : PanelSystem q p)
    (hforest : F.graph.IsAcyclic) (c : Fin q → State → Cost)
    (rootOf : Fin q → Fin q) (hr : F.IsComponentRootMap rootOf)
    (v : Fin q) (t : State) :
    F.pinned c v t =
      F.localCost c v t + ∑ u ∈ (roots rootOf).erase (rootOf v), F.localMin c u := by
  sorry

theorem budget_exclusion {q p : ℕ} (F : PanelSystem q p)
    (c : Fin q → State → Cost) (x : Fin q → State) (hx : F.Satisfies x)
    (K : Cost) (hK : totalCost c x ≤ K) (v : Fin q) (t : State)
    (ht : K < F.pinned c v t) :
    x v ≠ t := by
  sorry

theorem five_leaf_projection_unique (i : Fin 5) (a b : Row)
    (ha : a ∈ compatibleRows5) (hb : b ∈ compatibleRows5)
    (h : ∀ j ≠ i, a j = b j) :
    a = b := by
  sorry

theorem anchored_completion_exists_unique {q p : ℕ} (F : PanelSystem q p)
    (reference : Finset (Fin q)) (privatePlace : Fin p → Fin 5)
    (hcoords : F.Agrees reference privatePlace)
    (hrows : ∀ f, F.rows f = compatibleRows5)
    (a : Fin q → State)
    (hextend : ∀ f, ∃ b ∈ F.rows f,
      ∀ j ≠ privatePlace f, b j = a (F.slot f j)) :
    ∃! x, AnchoredAssignment reference a x ∧ F.Satisfies x := by
  sorry

theorem anchored_completion_optimal {q p : ℕ} (F : PanelSystem q p)
    (reference : Finset (Fin q)) (privatePlace : Fin p → Fin 5)
    (hcoords : F.Agrees reference privatePlace)
    (hrows : ∀ f, F.rows f = compatibleRows5)
    (c : Fin q → State → Cost) (a x : Fin q → State)
    (ha : AnchoredAssignment reference a x) (hx : F.Satisfies x) :
    sInf {v | ∃ y, AnchoredAssignment reference a y ∧
      F.Satisfies y ∧ totalCost c y = v} = totalCost c x := by
  sorry

end QuartetForest
