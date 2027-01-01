module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

theorem critical_mode {d : ℕ} (B W : Channel d) (he : Critical B) :
    ∃ (a : Fin d) (u v : Vec d) (c : ℝ), 0 < c ∧ ∀ n : ℕ,
      ((B ^ n).mulVec u a)^2 + ((B ^ n).mulVec v a)^2 = c ∧
      energy B W n u + energy B W n v = n * (form W u + form W v) := by
  sorry

end CriticalCensus
