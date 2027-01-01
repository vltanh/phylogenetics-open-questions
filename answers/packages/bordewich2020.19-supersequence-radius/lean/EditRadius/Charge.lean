module

public import EditRadius.Carve

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem keep_flanks (L R U V : Word) :
    lev (L ++ U ++ R) (L ++ V ++ R) ≤ lev U V := by
  sorry

theorem charge {X T L A R U : Word} {n : ℕ} {t : Track X T n} (h : Carve t L A R U) :
    ∃ c, lev (L ++ copies U c ++ R) T + lev A (copies U c) ≤ n := by
  sorry

end EditRadius
