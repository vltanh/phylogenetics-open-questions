module

public import CriticalCensus.Forest

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem restriction_stochastic {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hM : Stochastic M) (hR : Closed M (Set.range e)) : Stochastic (restricted M e) := by
  sorry

theorem restriction_forest {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hR : Closed M (Set.range e)) (b n : ℕ) (x : Level r) (f : Level q → ℝ) :
    forest b M n (x.map e) f = forest b (restricted M e) n x (fun t => f (t.map e)) := by
  sorry

end CriticalCensus
