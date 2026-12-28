module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace IsingPair

/-- Correlations b=E[XY], c=E[XZ], t=E[YZ], with Y chosen as the stronger singleton. -/
structure Correlations where
  b : ℝ
  c : ℝ
  t : ℝ
  c_nonneg : 0 ≤ c
  ordered : c ≤ b
  b_lt : b < 1
  lower : b*c ≤ t
  upper : b*t ≤ c
  t_lt : t < 1

def high (b c t : ℝ) := (b+c)/(1+t)
def low (b c t : ℝ) := (b-c)/(1-t)
def score (f : ℝ → ℝ) (b c t : ℝ) :=
  (1+t)/2*f (high b c t)+(1-t)/2*f (low b c t)
def phi (x : ℝ) := ((1+x)*Real.log (1+x)+(1-x)*Real.log (1-x))/2

/-- One sign choice from each pair of configurations related by a global spin flip.
The numerator of each log ratio is eight times the probability of that atom. -/
def information (b c t : ℝ) :=
  (1+t+b+c)/4*Real.log ((1+t+b+c)/(1+t)) +
  (1+t-b-c)/4*Real.log ((1+t-b-c)/(1+t)) +
  (1-t+b-c)/4*Real.log ((1-t+b-c)/(1-t)) +
  (1-t-b+c)/4*Real.log ((1-t-b+c)/(1-t))

def spin (x : Bool) : ℝ := if x then 1 else -1

/-- The flip-symmetric triple mass in its three pair-correlation coordinates. -/
def atom (b c t : ℝ) (x y z : Bool) :=
  (1+b*spin x*spin y+c*spin x*spin z+t*spin y*spin z)/8

def moment (p : Bool → Bool → Bool → ℝ) (f : Bool → Bool → Bool → ℝ) :=
  ∑ x, ∑ y, ∑ z, p x y z * f x y z

/-- Shannon mutual information for a joint table whose focal spin is uniform. -/
def binaryInformation {S : Type*} [Fintype S] (p : Bool → S → ℝ) :=
  ∑ x, ∑ o, p x o * Real.log (p x o / ((p true o+p false o)/2))

end IsingPair
-- END SHARED DEFINITIONS
