module

public import CriticalCensus.Truncation
public import CriticalCensus.GrowingMode
public import CriticalCensus.Observable

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem bounded_second {q b : ℕ} {M : Channel q} {r K : ℝ} (hb : 2 ≤ b)
    (hM : Stochastic M) (hr : 0 < r) (hbr : 1 < (b:ℝ)*r) (hK : 0 < K)
    (u : Vec q) (hm : ∀ n : ℕ, ∀ a, ((M^n).mulVec u a)^2 ≤ r^n * K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n i, second b M u n i ≤ r^n * C := by
  sorry

theorem strict_separation {q b : ℕ} {M : Channel q} (hb : 2 ≤ b) (hM : Stochastic M)
    (hg : ¬ Below b M) :
    ∃ (i j : Fin q) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, ε ≤ distance b M n i j := by
  sorry

end CriticalCensus
