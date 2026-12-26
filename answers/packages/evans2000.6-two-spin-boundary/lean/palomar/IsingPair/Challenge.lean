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

namespace IsingPairChallenge
open IsingPair

/-- Result 1. -/
theorem triple_marginal (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (x y z : Bool) :
    p x y z = atom (moment p (fun x y _ => spin x *spin y))
      (moment p (fun x _ z => spin x*spin z)) (moment p (fun _ y z => spin y*spin z)) x y z := by
  sorry

/-- Result 1. -/
theorem triple_information (b c t : ℝ) :
    binaryInformation (fun x (o : Bool × Bool) => atom b c t x o.1 o.2) = information b c t := by
  sorry

/-- Result 1. -/
theorem information_score (r : Correlations) : information r.b r.c r.t = score phi r.b r.c r.t := by
  sorry

/-- Result 2. -/
theorem posterior_contraction (r : Correlations) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc 0 1) f) :
    score f r.b r.c r.t ≤ score f r.b r.c (r.b*r.c) := by
  sorry

/-- Result 3. -/
theorem marginal_bound (p : Bool → Bool → Bool → ℝ)
    (flip : ∀ x y z, p (!x) (!y) (!z) = p x y z)
    (norm : moment p (fun _ _ _ => 1) = 1) (r : Correlations)
    (xy : moment p (fun x y _ => spin x*spin y) = r.b)
    (xz : moment p (fun x _ z => spin x*spin z) = r.c)
    (yz : moment p (fun _ y z => spin y*spin z) = r.t) :
    binaryInformation (fun x (o : Bool × Bool) => p x o.1 o.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  sorry

/-- Result 3. -/
theorem sharp_attained (r : Correlations) (h : r.t=r.b*r.c) :
    information r.b r.c r.t = phi r.b + phi r.c - phi (r.b*r.c) := by
  sorry

/-- Result 3. -/
theorem phi_pos {x : ℝ} (hx : 0<x) (hx' : x≤1) : 0 < phi x := by
  sorry

/-- Result 3. -/
theorem pair_subadditivity (r : Correlations) :
    information r.b r.c r.t ≤ phi r.b + phi r.c := by
  sorry

/-- Result 3. -/
theorem screened_bound {T : Type*} [Fintype T] (r : Correlations)
    (K : (Bool × Bool) → T → ℝ) (hk : ∀ o u, K o u ≠ 0)
    (norm : ∀ o, ∑ u, K o u = 1) :
    binaryInformation (fun x (z : (Bool × Bool) × T) =>
      atom r.b r.c r.t x z.1.1 z.1.2 * K z.1 z.2) ≤ phi r.b+phi r.c-phi (r.b*r.c) := by
  sorry

/-- Result 4. -/
theorem star_factor {b c t : ℝ} (hb : 0<b) (hc : 0<c) (ht : 0<t)
    (hbc : b*c≤t) (hbt : b*t≤c) (hct : c*t≤b) :
    ∃ a d e : ℝ, a ∈ Set.Icc 0 1 ∧ d ∈ Set.Icc 0 1 ∧ e ∈ Set.Icc 0 1 ∧
      ∀ x y z : Bool, atom b c t x y z =
        (∑ s : Bool, (1+a*spin s*spin x)*(1+d*spin s*spin y)*(1+e*spin s*spin z))/16 := by
  sorry

/-- Result 4. -/
theorem glue_factors {I : Type*} [Fintype I] [DecidableEq I] (F : I → ℝ) (G : I → Bool → ℝ)
    (local_eq : ∀ i, F i = ∑ s, G i s) :
    (∏ i, F i) = ∑ hidden : I → Bool, ∏ i, G i (hidden i) := by
  sorry

end IsingPairChallenge
