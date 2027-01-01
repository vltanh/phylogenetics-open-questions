module

public import CriticalCensus.Drift
public import CriticalCensus.Noise

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem variance_signal {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    let m := fun j => forest b M h [j] (fun ys => dotProduct u (centered b π h ys))
    (∑ i, π i * ∑ j, M i j * (m j - M.mulVec m i)^2) =
      form (innovation M π) (((dual b M)^h).mulVec u) := by
  sorry

end CriticalCensus
