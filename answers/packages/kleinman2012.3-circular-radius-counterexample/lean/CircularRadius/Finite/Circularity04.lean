module

public import CircularRadius.Finite.Circularity03

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

theorem circularity_row_12 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 12 ↔ ∀ c ∈ compatibleTours 12, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 12 ↔ ∀ c ∈ ({{(0, 2), (0, 3), (1, 2), (1, 4), (2, 0), (2, 1), (3, 0), (3, 4), (4, 1), (4, 3)}, {(0, 2), (0, 3), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (4, 1), (4, 2)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_13 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 13 ↔ ∀ c ∈ compatibleTours 13, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 13 ↔ ∀ c ∈ ({{(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3)}, {(0, 2), (0, 3), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (4, 1), (4, 2)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

theorem circularity_row_14 : ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 14 ↔ ∀ c ∈ compatibleTours 14, crossings c s.val = 4) := by
  rw [compatibleTours_eq]
  change ∀ s : Fin 16, s.val ≠ 0 →
    (s.val ∈ system 14 ↔ ∀ c ∈ ({{(0, 2), (0, 3), (1, 3), (1, 4), (2, 0), (2, 4), (3, 0), (3, 1), (4, 1), (4, 2)}, {(0, 2), (0, 4), (1, 3), (1, 4), (2, 0), (2, 3), (3, 1), (3, 2), (4, 0), (4, 1)}} : Finset Tour), crossings c s.val = 4)
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  intro s
  fin_cases s <;> decide +kernel

end CircularRadius
