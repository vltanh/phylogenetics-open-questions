module

public import BudgetedRoutes.Defs

public section

open scoped BigOperators

namespace BudgetedRoutes

noncomputable section

attribute [local instance] Classical.propDecidable

theorem budget_walk_eq {V : Type} (source target : V) (B : ℕ) (p : List (Road V)) :
    budgetWalk target source B p ↔ routeFrom target source p ∧ resource p ≤ B := by
  sorry

theorem length_le_budget {V : Type} (source target : V) (B : ℕ) (p : List (Road V))
    (hp : budgetWalk target source B p) :
    p.length ≤ B := by
  sorry

theorem lagrangian_consistent {V : Type} (t : ℚ) (e : Road V) (q : ℕ) (he : e.resource ≤ q)
    (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (bellman : ∀ μ ∈ M, D μ e.tail ≤ e.cost t + μ * e.resource + D μ e.head) :
    heuristic D M hn e.tail q ≤ e.cost t + heuristic D M hn e.head (q - e.resource) := by
  sorry

theorem lagrangian_admissible {V : Type} (t : ℚ) (v target : V) (q : ℕ)
    (p : List (Road V)) (hp : budgetWalk target v q p)
    (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (nonnegative : ∀ μ ∈ M, 0 ≤ μ)
    (relaxedBound : ∀ μ ∈ M, D μ v ≤ pathCost p t + μ * resource p) :
    heuristic D M hn v q ≤ pathCost p t := by
  sorry

theorem qualifying_suffix_passes_bound {V : Type} (t best cap ε : ℚ)
    (before after : List (Road V)) (hcap : best ≤ cap)
    (hnear : pathCost (before ++ after) t ≤ best + ε) (estimate : ℚ)
    (hlower : estimate ≤ pathCost after t) :
    pathCost before t + estimate ≤ cap + ε := by
  sorry

theorem reduced_cost_telescopes {V : Type} (source target : V) (B : ℕ)
    (p : List (Road V)) (hp : budgetWalk target source B p) (t : ℚ) (D : V → ℕ → ℚ)
    (hgoal : ∀ r, D target r = 0) :
    totalReducedCost t D B p = pathCost p t - D source B := by
  sorry

theorem some_near_iff_checkpoint {I : Type} [Fintype I] [Nonempty I]
    (a b : I → ℚ) (lo hi ε : ℚ) (i : I) (C : Checkpoints (optimum a b) lo hi) :
    (∃ t, lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) ↔
    ∃ t ∈ C.points, line (a i) (b i) t ≤ optimum a b t + ε := by
  sorry

theorem qualifying_is_closed_interval {I : Type} [Fintype I] [Nonempty I]
    (a b : I → ℚ) (lo hi ε : ℚ) (i : I)
    (has : ∃ t, lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) :
    ∃ l r : ℚ, lo ≤ l ∧ l ≤ r ∧ r ≤ hi ∧
      ∀ t : ℚ, (lo ≤ t ∧ t ≤ hi ∧ line (a i) (b i) t ≤ optimum a b t + ε) ↔ l ≤ t ∧ t ≤ r := by
  sorry

theorem tariff_example (t : ℚ) (_ht : 0 ≤ t ∧ t ≤ 4) :
    optimum exampleTime exampleToll t = min (2 + 4 * t) 10 ∧
    (6 + 2 * t = optimum exampleTime exampleToll t ↔ t = 2) ∧
    (7 + 2 * t ≤ optimum exampleTime exampleToll t + 2 ↔ 3 / 2 ≤ t ∧ t ≤ 5 / 2) := by
  sorry

end

end BudgetedRoutes
