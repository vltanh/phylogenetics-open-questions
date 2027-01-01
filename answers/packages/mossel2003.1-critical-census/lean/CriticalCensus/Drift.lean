module

public import CriticalCensus.Moments

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem block_mean {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (j h : ℕ)
    (xs : Level (d+1)) (hlen : xs.length = b^j) (u : Vec d) :
    forest b M h xs (fun ys => dotProduct u (centered b π (j+h) ys)) =
      dotProduct u (((dual b M)^h).transpose.mulVec (centered b π j xs)) := by
  sorry

end CriticalCensus
