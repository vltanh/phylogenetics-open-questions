module

public import CubeHMM.Algebra
public import CubeHMM.Dynamics

@[expose] public section

namespace CubeHMM

variable {I Q : Type*} [Fintype I] [DecidableEq I] [DecidableEq Q]

theorem symmetric_uniform_iff (q : Cube I → Q) :
    UniformLumpable q flip ↔
      ∀ x y, q x = q y ↔ Period q (xorCube x y) := by
  rw [uniform_iff_events, flip_iff_cosets]

theorem directed_uniform_iff (q : Cube I → Q) :
    UniformLumpable q putEvents ↔
      ∀ x y, q x = q y ↔ ∀ i, Essential q i → x i = y i := by
  rw [uniform_iff_events, put_iff_coordinates]

theorem source_uniform_iff (q : Cube I → Q) :
    UniformLumpable q sourceEvents ↔
      Function.Injective q ∨ ∀ x y, q x = q y := by
  rw [uniform_iff_events, source_iff_trivial]

theorem stacked_display_not_uniform :
    ¬ UniformLumpable stackedDisplay flip := by
  rw [uniform_iff_events]
  exact stacked_display_not_compatible

theorem stacked_clades_not_uniform :
    ¬ UniformLumpable stackedClades flip := by
  rw [uniform_iff_events]
  exact stacked_clades_not_compatible

end CubeHMM
