module

public import EditRadius.MovingStage

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem MovingStage.proceed {W : Word} {A : Finset ℕ} {r a b p : ℕ} {z l : List Event}
    {s t : Duo} {m v : List Duo} (g : MovingStage W A r z l m v s t a b p)
    (hz : legal W.length A 0 z) (sz : z.length ≤ 2*r)
    (recursion : ∀ l', Stage W A r z l' v → stays W r z l' v) :
    stays W r z l (m++v) := by
  sorry

end EditRadius
