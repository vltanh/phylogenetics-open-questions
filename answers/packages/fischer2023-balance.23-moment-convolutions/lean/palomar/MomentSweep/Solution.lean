module
public import MomentSweep.Results
public section

namespace MomentSweepChallenge
open MomentSweep

theorem plane_count (N : ℕ) : total PlaneAt 0 N = cat N :=
  MomentSweep.plane_count N

theorem transfer (r N : ℕ) : raw r N = (total PlaneAt r N : ℚ) / cat N :=
  MomentSweep.transfer r N

theorem moment_formula (r N : ℕ) (hr : 0 < r) :
    total PlaneAt r N = resolve (source r) N :=
  MomentSweep.moment_formula r N hr

theorem mean_formula (N : ℕ) : raw 1 N = (firstTotal N : ℚ) / cat N :=
  MomentSweep.mean_formula N

theorem second_formula (N : ℕ) : raw 2 N = (secondTotal N : ℚ) / cat N :=
  MomentSweep.second_formula N

theorem variance_formula (N : ℕ) : raw 2 N - (raw 1 N)^2 =
    (secondTotal N : ℚ) / cat N - ((firstTotal N : ℚ) / cat N)^2 :=
  MomentSweep.variance_formula N

theorem corrected (r N : ℕ) : correctedRaw r N = (scale N)^r * raw r N :=
  MomentSweep.corrected r N

theorem corrected_variance (N : ℕ) : correctedRaw 2 N - (correctedRaw 1 N)^2 =
    (scale N)^2 * (raw 2 N - (raw 1 N)^2) :=
  MomentSweep.corrected_variance N

theorem triangular (p h k : ℕ) (U V : ℕ → ℕ) (hk : k < 2^h) :
    blocks (fun i => (U i : ℤ)) (fun i => (V i : ℤ)) p h 0 k = (weighted p U V k : ℤ) :=
  MomentSweep.triangular p h k U V hk

theorem layer_bound (M : ℕ → ℕ) (h : ℕ)
    (hM : ∀ a b : ℕ, 0 < a → 0 < b → a * M b ≤ M (a*b)) :
    layerCost M h ≤ h * M (2^h) :=
  MomentSweep.layer_bound M h hM

end MomentSweepChallenge
