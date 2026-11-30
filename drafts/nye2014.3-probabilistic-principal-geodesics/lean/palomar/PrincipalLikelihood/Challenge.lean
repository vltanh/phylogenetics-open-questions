import Mathlib

noncomputable section
namespace PrincipalLikelihoodChallenge
section Definitions
/-! Definitions for the normalized principal-line model on a finite metric spider.
The metric projection and Gaussian reference measure are discussed in the paper.
All expressions below are actual radius-coordinate energies and sample sums. -/


def signedCoordinate {k : ℕ} (j h i : Fin k) (r : ℝ) : ℝ :=
  if i = j then r else if i = h then -r else 0

def residualSq {k : ℕ} (j h i : Fin k) (r : ℝ) : ℝ :=
  if i = j ∨ i = h then 0 else r ^ 2

def pointEnergy {k : ℕ} (lam gam a : ℝ) (j h i : Fin k) (r : ℝ) : ℝ :=
  lam * residualSq j h i r + gam * (signedCoordinate j h i r - a) ^ 2

def firstMoment {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ) (j : Fin k) : ℝ :=
  ∑ t, if I t = j then R t else 0

def secondMoment {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ) (j : Fin k) : ℝ :=
  ∑ t, if I t = j then (R t) ^ 2 else 0

def totalSecond {n : ℕ} (R : Fin n → ℝ) : ℝ := ∑ t, (R t) ^ 2

def sampleEnergy {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a : ℝ) (j h : Fin k) : ℝ :=
  ∑ t, pointEnergy lam gam a j h (I t) (R t)

def reducedLogLikelihood {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a partitionLog : ℝ) (j h : Fin k) : ℝ :=
  -lam * totalSecond R + (lam - gam) * (secondMoment I R j + secondMoment I R h) +
  2 * gam * a * (firstMoment I R j - firstMoment I R h) - (n : ℝ) * partitionLog

/-- The axis-integral constant is A>0, and the total off-axis integral is B>0.
For a k-spider they are sqrt(pi/gamma) and (k-2)*sqrt(pi)/(2*sqrt(lambda)). -/
def axisWeight (A B gam a : ℝ) : ℝ := A / (A + B * Real.exp (-gam * a ^ 2))

def modelPartition (A B gam a : ℝ) : ℝ := A + B * Real.exp (-gam * a ^ 2)

def tiltedPartition (A B gam a : ℝ) : ℝ := A * Real.exp (gam * a ^ 2) + B

def logTiltedPartition (A B gam a : ℝ) : ℝ := Real.log (tiltedPartition A B gam a)

def momentMap (A B gam a : ℝ) : ℝ := a * axisWeight A B gam a

def gaussianCoordVariance (w gam a : ℝ) : ℝ :=
  w / (2 * gam) + a ^ 2 * w * (1 - w)

def locationInformation (w gam a : ℝ) : ℝ :=
  2 * gam * w + 4 * gam ^ 2 * a ^ 2 * w * (1 - w)

/-- A factor gain is its best active log likelihood minus its null log likelihood. -/
def factorGain (active null : ℝ) : ℝ := active - null
end Definitions

theorem signed_coordinate_difference {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate j h i r =
      (if i = j then r else 0) - (if i = h then r else 0) := by
  sorry

theorem signed_coordinate_square {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate j h i r ^ 2 =
      (if i = j then r ^ 2 else 0) + (if i = h then r ^ 2 else 0) := by
  sorry

theorem residual_pythagorean {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    residualSq j h i r + signedCoordinate j h i r ^ 2 = r ^ 2 := by
  sorry

theorem energy_signed_expansion {k : ℕ} (j h i : Fin k)
    (hjk : j ≠ h) (r lam gam a : ℝ) :
    pointEnergy lam gam a j h i r =
      lam * r ^ 2 - (lam - gam) * signedCoordinate j h i r ^ 2 -
        2 * gam * a * signedCoordinate j h i r + gam * a ^ 2 := by
  sorry

theorem sample_signed_sum {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (j h : Fin k) (hjk : j ≠ h) :
    (∑ t, signedCoordinate j h (I t) (R t)) = firstMoment I R j - firstMoment I R h := by
  sorry

theorem sample_signed_square {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (j h : Fin k) (hjk : j ≠ h) :
    (∑ t, signedCoordinate j h (I t) (R t) ^ 2) =
      secondMoment I R j + secondMoment I R h := by
  sorry

theorem sample_energy_expansion {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a : ℝ) (j h : Fin k) (hjk : j ≠ h) :
    sampleEnergy I R lam gam a j h =
      lam * totalSecond R - (lam - gam) * (secondMoment I R j + secondMoment I R h) -
        2 * gam * a * (firstMoment I R j - firstMoment I R h) + (n : ℝ) * gam * a ^ 2 := by
  sorry

theorem exact_reduced_likelihood {k n : ℕ} (I : Fin n → Fin k) (R : Fin n → ℝ)
    (lam gam a partitionLog : ℝ) (j h : Fin k) (hjk : j ≠ h) :
    -sampleEnergy I R lam gam a j h -
      (n : ℝ) * (-gam * a ^ 2 + partitionLog) =
      reducedLogLikelihood I R lam gam a partitionLog j h := by
  sorry

theorem origin_anchored_pair_score (Sj Sh total logM lam gam : ℝ) (n : ℕ) :
    -lam * total + (lam - gam) * (Sj + Sh) + 2 * gam * 0 * 0 - (n : ℝ) * logM =
      -lam * total - (n : ℝ) * logM + (lam - gam) * (Sj + Sh) := by
  sorry

theorem origin_pair_order (Sj Sh Si St lam gam : ℝ)
    (hgam : gam < lam) (h : Si + St ≤ Sj + Sh) :
    (lam - gam) * (Si + St) ≤ (lam - gam) * (Sj + Sh) := by
  sorry

theorem signed_orientation_swap {k : ℕ} (j h i : Fin k) (hjk : j ≠ h) (r : ℝ) :
    signedCoordinate h j i r = -signedCoordinate j h i r := by
  sorry

theorem energy_orientation_swap {k : ℕ} (j h i : Fin k)
    (hjk : j ≠ h) (r lam gam a : ℝ) :
    pointEnergy lam gam (-a) h j i r = pointEnergy lam gam a j h i r := by
  sorry

theorem partition_factor (A B t : ℝ) :
    Real.exp (-t) * (A * Real.exp t + B) = A + B * Real.exp (-t) := by
  sorry

theorem weight_positive (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < axisWeight A B gam a := by
  sorry

theorem weight_lt_one (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    axisWeight A B gam a < 1 := by
  sorry

theorem weight_in_unit_interval (A B gam a : ℝ) (hA : 0 < A) (hB : 0 < B) :
    0 < axisWeight A B gam a ∧ axisWeight A B gam a < 1 := by
  sorry

theorem information_variance_identity (w gam a : ℝ) (hgam : gam ≠ 0) :
    4 * gam ^ 2 * gaussianCoordVariance w gam a = locationInformation w gam a := by
  sorry

theorem information_strictly_positive (w gam a : ℝ) (hw0 : 0 < w)
    (hw1 : w < 1) (hgam : 0 < gam) : 0 < locationInformation w gam a := by
  sorry

theorem unique_location_from_monotonicity (A B gam a b : ℝ)
    (hmono : StrictMono (momentMap A B gam))
    (ha : momentMap A B gam a = b)
    : (∀ c, momentMap A B gam c = b → c = a) := by
  sorry

theorem moment_map_sign (A B gam a : ℝ) (hweight : 0 < axisWeight A B gam a)
    (ha : 0 < a) : 0 < momentMap A B gam a := by
  sorry

theorem location_radius_certificate (a b w0 w R : ℝ)
    (hw0 : 0 < w0) (hdom : w0 ≤ w) (hr : |b| ≤ R) (hroot : a * w = b) :
    |a| ≤ R / w0 := by
  sorry

theorem product_likelihood_gain_identity {m : ℕ}
    (base active : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ h, if h ∈ S then active h else base h) =
      (∑ h, base h) + ∑ h ∈ S, factorGain (active h) (base h) := by
  sorry

theorem gain_exchange_order (gselected gnew remaining : ℝ)
    (h : gnew ≤ gselected) :
    remaining + gnew ≤ remaining + gselected := by
  sorry

theorem rank_gain_increment (prior next : ℝ) :
    (prior + next) - prior = next := by
  sorry

theorem factor_improvement_iff (active null : ℝ) :
    0 < factorGain active null ↔ null < active := by
  sorry

theorem margin_preserves_pair (winner loser winner' loser' eta : ℝ)
    (hmargin : loser + 2 * eta < winner)
    (hgoodW : winner - eta ≤ winner')
    (hgoodL : loser' ≤ loser + eta) :
    loser' < winner' := by
  sorry

theorem nested_loglikelihood_scree (base gain : ℝ) :
    (base + gain) - base = gain := by
  sorry

theorem optional_gain_nonnegative (g : ℝ) :
    0 ≤ max g 0 := by
  sorry

theorem witness_moment_values :
    (1 : ℚ) ^ 2 = 1 ∧ (2 : ℚ) ^ 2 = 4 ∧ (3 : ℚ) ^ 2 = 9 := by
  sorry

theorem witness_origin_top_pair :
    ((4 : ℚ) + 9 > 1 + 9) ∧ (4 + 9 > 1 + 4) := by
  sorry

theorem witness_rate_separation :
    (0 : ℚ) < (101 / 100) - 1 := by
  sorry

end PrincipalLikelihoodChallenge
