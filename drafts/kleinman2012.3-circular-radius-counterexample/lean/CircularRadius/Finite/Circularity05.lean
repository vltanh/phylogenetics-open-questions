module

public import CircularRadius.Finite.Circularity04

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem circularity_row_15 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 15 ↔ ∀ c ∈ compatibleTours 15, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 15 ↔ ∀ c ∈ ({{(0, 2), (0, 4), (1, 2), (1, 3), (2, 0), (2, 1), (3, 1), (3, 4), (4, 0), (4, 3)}, {(0, 2), (0, 4), (1, 3), (1, 4), (2, 0), (2, 3), (3, 1), (3, 2), (4, 0), (4, 1)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_16 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 16 ↔ ∀ c ∈ compatibleTours 16, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 16 ↔ ∀ c ∈ ({{(0, 1), (0, 2), (1, 0), (1, 4), (2, 0), (2, 3), (3, 2), (3, 4), (4, 1), (4, 3)}, {(0, 2), (0, 4), (1, 3), (1, 4), (2, 0), (2, 3), (3, 1), (3, 2), (4, 0), (4, 1)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_17 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 17 ↔ ∀ c ∈ compatibleTours 17, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 17 ↔ ∀ c ∈ ({{(0, 1), (0, 3), (1, 0), (1, 2), (2, 1), (2, 4), (3, 0), (3, 4), (4, 2), (4, 3)}, {(0, 2), (0, 3), (1, 2), (1, 4), (2, 0), (2, 1), (3, 0), (3, 4), (4, 1), (4, 3)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

end CircularRadius
