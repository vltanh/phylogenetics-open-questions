module

public import GreedyLoose.Defs

public section

namespace GreedyLoose

open scoped BigOperators

theorem obstruction_test {X : Finset ℕ} {C : Profile} {A : System}
    (ha : A ⊆ vertices X C) : feasible X A ↔ independent (edges X C) A := by
  sorry

theorem obstruction_card {X : Finset ℕ} {C : Profile} (h : valid X C) {E : System}
    (he : E ∈ edges X C) : E.card = 2 ∨ E.card = 3 := by
  sorry

theorem universal_loose {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (loose X C) ∧ ∀ p ∈ pool C,
      (p ∈ loose X C ↔ ∀ A, maximalSystem X C A → p ∈ A) := by
  sorry

theorem greedy_optimal {X : Finset ℕ} {C : Profile} (h : valid X C) (seed : System)
    (hs : compatible X seed) (hp : seed ⊆ pool C) (order : List Feature)
    (ho : order.Nodup ∧ order.toFinset = vertices X C) :
    extension X C seed (greedy X C seed order) ∧
    ∀ T, extension X C seed T → lexAtLeast order (greedy X C seed order) T := by
  sorry

theorem default_protection {X : Finset ℕ} {C : Profile} (h : valid X C) :
    compatible X (defaultSeed C) ∧ defaultSeed C ⊆ pool C := by
  sorry

end GreedyLoose
