module

public import CriticalCensus.Subnetwork

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem restriction_tv {q r : ℕ} {M : Channel q} {e : Fin r ↪ Fin q}
    (hM : Stochastic M) (hR : Closed M (Set.range e)) (b n : ℕ) (i j : Fin r) :
    distance b M n (e i) (e j) = distance b (restricted M e) n i j := by
  sorry

end CriticalCensus
