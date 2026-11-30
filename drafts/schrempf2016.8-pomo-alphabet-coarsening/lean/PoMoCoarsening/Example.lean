import PoMoCoarsening.Main

namespace PoMoCoarsening

theorem example_mutation_lumpable (ε : ℝ) : MutationLumpable (exampleQ ε) exampleMap := by
  intro a b hab d hd
  fin_cases a <;> fin_cases b <;> cases d <;>
    norm_num [exampleMap, aggregateRate, exampleQ, Fin.sum_univ_succ] at *

theorem example_pomo_not_lumpable (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N)
    (drift : (Bool → ℕ) → (Observation Bool → ℝ) → ℝ) :
    ¬Lumpable (exampleQ ε) exampleMap N drift := by
  apply internal_edge_obstruction (exampleQ ε) exampleMap N drift hN
    (0 : Fin 3) (1 : Fin 3) (0 : Fin 3) true
  · decide
  · simpa [exampleQ] using hε
  · decide
  · rfl
  · decide
  · simpa [aggregateRate, exampleQ, exampleMap, Fin.sum_univ_succ] using hε

end PoMoCoarsening
