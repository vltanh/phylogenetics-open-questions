import Mathlib

open scoped BigOperators

namespace BudgetedRoutesChallenge

noncomputable section

attribute [local instance] Classical.propDecidable

structure Road (V : Type) where
  identifier : ℕ
  tail : V
  head : V
  resource : ℕ
  positive : 0 < resource
  time : ℚ
  toll : ℚ
  time_nonnegative : 0 ≤ time
  toll_nonnegative : 0 ≤ toll

def Road.cost {V : Type} (e : Road V) (t : ℚ) : ℚ := e.time + e.toll * t

def routeFrom {V : Type} (target : V) : V → List (Road V) → Prop
  | v, [] => v = target
  | v, e :: rest => v ≠ target ∧ e.tail = v ∧ routeFrom target e.head rest

def budgetWalk {V : Type} (target : V) : V → ℕ → List (Road V) → Prop
  | v, _, [] => v = target
  | v, remaining, e :: rest => v ≠ target ∧ e.tail = v ∧ e.resource ≤ remaining ∧
      budgetWalk target e.head (remaining - e.resource) rest

def resource {V : Type} (route : List (Road V)) : ℕ := (route.map Road.resource).sum

def pathCost {V : Type} (route : List (Road V)) (tariff : ℚ) : ℚ :=
  (route.map fun e => e.cost tariff).sum

theorem budget_walk_eq {V : Type} (source target : V) (B : ℕ) (p : List (Road V)) :
    budgetWalk target source B p ↔ routeFrom target source p ∧ resource p ≤ B := by
  sorry

theorem length_le_budget {V : Type} (source target : V) (B : ℕ) (p : List (Road V))
    (hp : budgetWalk target source B p) :
    p.length ≤ B := by
  sorry

def heuristic {V : Type} (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (v : V) (remaining : ℕ) : ℚ :=
  M.sup' hn fun μ => D μ v - μ * remaining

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

def totalReducedCost {V : Type} (t : ℚ) (D : V → ℕ → ℚ) :
    ℕ → List (Road V) → ℚ
  | _, [] => 0
  | q, e :: rest =>
    e.cost t + D e.head (q - e.resource) - D e.tail q +
      totalReducedCost t D (q - e.resource) rest

theorem reduced_cost_telescopes {V : Type} (source target : V) (B : ℕ)
    (p : List (Road V)) (hp : budgetWalk target source B p) (t : ℚ) (D : V → ℕ → ℚ)
    (hgoal : ∀ r, D target r = 0) :
    totalReducedCost t D B p = pathCost p t - D source B := by
  sorry

def line (a b t : ℚ) : ℚ := a + b * t

def optimum {I : Type} [Fintype I] [Nonempty I] (a b : I → ℚ) (t : ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => line (a i) (b i) t)

structure Checkpoints (F : ℚ → ℚ) (lo hi : ℚ) where
  points : Finset ℚ
  inside : ∀ t ∈ points, lo ≤ t ∧ t ≤ hi
  cover : ∀ t, lo ≤ t → t ≤ hi → ∃ l ∈ points, ∃ r ∈ points,
    l ≤ t ∧ t ≤ r ∧ ∃ a b : ℚ, ∀ x, l ≤ x → x ≤ r → F x = line a b x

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

def exampleTime : Fin 4 → ℚ := ![2, 10, 6, 7]
def exampleToll : Fin 4 → ℚ := ![4, 0, 2, 2]

theorem tariff_example (t : ℚ) (ht : 0 ≤ t ∧ t ≤ 4) :
    optimum exampleTime exampleToll t = min (2 + 4 * t) 10 ∧
    (6 + 2 * t = optimum exampleTime exampleToll t ↔ t = 2) ∧
    (7 + 2 * t ≤ optimum exampleTime exampleToll t + 2 ↔ 3 / 2 ≤ t ∧ t ≤ 5 / 2) := by
  sorry

end

end BudgetedRoutesChallenge
