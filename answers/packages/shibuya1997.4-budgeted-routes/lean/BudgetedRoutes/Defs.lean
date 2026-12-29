module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace BudgetedRoutes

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

def heuristic {V : Type} (D : ℚ → V → ℚ) (M : Finset ℚ) (hn : M.Nonempty)
    (v : V) (remaining : ℕ) : ℚ :=
  M.sup' hn fun μ => D μ v - μ * remaining

def totalReducedCost {V : Type} (t : ℚ) (D : V → ℕ → ℚ) :
    ℕ → List (Road V) → ℚ
  | _, [] => 0
  | q, e :: rest =>
    e.cost t + D e.head (q - e.resource) - D e.tail q +
      totalReducedCost t D (q - e.resource) rest

def line (a b t : ℚ) : ℚ := a + b * t

def optimum {I : Type} [Fintype I] [Nonempty I] (a b : I → ℚ) (t : ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => line (a i) (b i) t)

structure Checkpoints (F : ℚ → ℚ) (lo hi : ℚ) where
  points : Finset ℚ
  inside : ∀ t ∈ points, lo ≤ t ∧ t ≤ hi
  cover : ∀ t, lo ≤ t → t ≤ hi → ∃ l ∈ points, ∃ r ∈ points,
    l ≤ t ∧ t ≤ r ∧ ∃ a b : ℚ, ∀ x, l ≤ x → x ≤ r → F x = line a b x

def exampleTime : Fin 4 → ℚ := ![2, 10, 6, 7]
def exampleToll : Fin 4 → ℚ := ![4, 0, 2, 2]

end

end BudgetedRoutes
