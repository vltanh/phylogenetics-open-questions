module

public import CriticalCensus.BranchSignal
public import CriticalCensus.BranchVariance
public import CriticalCensus.Energy

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

/-- **Equation 4** (`eq:covariance`). Stationary average of conditional block variances. -/
theorem block_covariance {d b : ℕ} {M : Channel (d+1)} {π : Vec (d+1)}
    (hb : 2 ≤ b) (hM : Stochastic M) (hπ : Stationary M π) (h : ℕ) (u : Vec d) :
    (∑ i, π i * variance (forest b M) b π h u i) =
      form (gramian (dual b M) (innovation M π) h) u := by
  have hstat (v : Vec (d+1)) :
      (∑ i, π i * ∑ j, M i j * v j) = ∑ i, π i * v i := by
    change dotProduct π (M.mulVec v) = dotProduct π v
    rw [Matrix.dotProduct_mulVec, show Matrix.vecMul π M = π from funext hπ.2.2]
  rw [← energy_identity, energy]
  induction h with
  | zero => simp [variance, forest]
  | succ h ih =>
    simp only [variance_recursion hb hM π h u, mul_add, Finset.sum_add_distrib]
    rw [hstat, ih, variance_signal hb hM hπ h u, Finset.sum_range_succ]

end CriticalCensus
