module

public import CriticalCensus.Monotonicity

@[expose] public noncomputable section

namespace CriticalCensus

open scoped Classical

theorem half_l1 {d : ℕ} {M : Channel (d+1)} (hM : Stochastic M)
    (b n : ℕ) (i j : Fin (d+1)) :
    distance b M n i j = (∑' c : Counts (d+1),
      |law b M n i (fun x => if x = c then 1 else 0) -
        law b M n j (fun x => if x = c then 1 else 0)|) / 2 := by
  sorry

end CriticalCensus
