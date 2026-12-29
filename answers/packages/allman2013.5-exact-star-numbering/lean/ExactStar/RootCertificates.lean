module

public import ExactStar.Defs

/-! Exact finite certificates for the existing literal root-merger experiment.
Each displayed table is proved directly by kernel reduction of rootKernel. -/

@[expose] public section
namespace ExactStar

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem caterpillar_root_table : ∀ (e : Fin 9) (t : Fin 15),
    rootKernel 3 (caterpillarForest e) t =
      ((![
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![1/3, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0],
        ![1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/9, 1/9, 1/9],
        ![1/3, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0],
        ![0, 0, 1/3, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0],
        ![0, 0, 0, 0, 0, 0, 1/3, 1/3, 0, 0, 0, 0, 0, 0, 1/3],
        ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]] : Fin 9 → Fin 15 → ℚ) e t) := by
  decide +kernel

theorem balanced_root_table : ∀ (e : Fin 4) (t : Fin 15),
    rootKernel 3 (balancedForest e) t =
      ((![
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
        ![1/3, 1/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/3, 1/3, 1/3, 0, 0],
        ![1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/18, 1/9, 1/9, 1/9]] : Fin 4 → Fin 15 → ℚ) e t) := by
  decide +kernel

end ExactStar
