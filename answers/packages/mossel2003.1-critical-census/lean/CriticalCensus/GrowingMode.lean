module

public import CriticalCensus.Rotation

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem growing_mode {q b : ℕ} {M : Channel q} (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (u v : Vec q) (i j : Fin q) (r c K : ℝ), 0 < r ∧ 1 < (b:ℝ)*r ∧ 0 < c ∧ 0 < K ∧
      ∀ n : ℕ,
      ((M^n).mulVec u i - (M^n).mulVec u j)^2 +
        ((M^n).mulVec v i - (M^n).mulVec v j)^2 = r^n * c ∧
      ∀ a, ((M^n).mulVec u a)^2 + ((M^n).mulVec v a)^2 ≤ r^n * K := by
  sorry

end CriticalCensus
