module

public import CriticalCensus.Moments
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem variance_recursion {d b : ℕ} {M : Channel (d+1)} (hb : 2 ≤ b)
    (hM : Stochastic M) (π : Vec (d+1)) (h : ℕ) (u : Vec d) (i : Fin (d+1)) :
    let m := fun j => forest b M h [j] (fun ys => dotProduct u (centered b π h ys))
    variance (forest b M) b π (h+1) u i =
      (∑ j, M i j * variance (forest b M) b π h u j) +
        ∑ j, M i j * (m j - M.mulVec m i)^2 := by
  sorry

end CriticalCensus
