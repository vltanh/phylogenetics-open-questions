module

public import CircularRadius.Finite.Circularity07

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem circularity_row_24 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 24 ↔ ∀ c ∈ compatibleTours 24, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 24 ↔ ∀ c ∈ ({{(0, 2), (0, 3), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (4, 1), (4, 2)}, {(0, 3), (0, 4), (1, 2), (1, 3), (2, 1), (2, 4), (3, 0), (3, 1), (4, 0), (4, 2)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_25 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 25 ↔ ∀ c ∈ compatibleTours 25, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 25 ↔ ∀ c ∈ ({{(0, 1), (0, 3), (1, 0), (1, 4), (2, 3), (2, 4), (3, 0), (3, 2), (4, 1), (4, 2)}, {(0, 2), (0, 3), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (4, 1), (4, 2)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_26 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 26 ↔ ∀ c ∈ compatibleTours 26, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 26 ↔ ∀ c ∈ ({{(0, 1), (0, 3), (1, 0), (1, 4), (2, 3), (2, 4), (3, 0), (3, 2), (4, 1), (4, 2)}, {(0, 3), (0, 4), (1, 2), (1, 4), (2, 1), (2, 3), (3, 0), (3, 2), (4, 0), (4, 1)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

end CircularRadius
