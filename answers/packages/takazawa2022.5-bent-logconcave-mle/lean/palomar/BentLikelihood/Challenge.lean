import Mathlib

noncomputable section
open Set MeasureTheory
namespace BentLikelihoodChallenge

/- Independent canonical definitions. No solution imports. -/
def BendPair (κ a b : ℝ) : Prop := κ * a + b ≤ 0 ∨ a + κ * b ≤ 0

def BentFamily {ι : Type*} (κ : ℝ) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j, BendPair κ a b

def ScaledFamily {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (S : ι → Set ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a ∈ S i, ∀ b ∈ S j,
    (if i = r then a else κ * a) + (if j = r then b else κ * b) ≤ 0

def SecantBound (κ c x y s t : ℝ) : Prop :=
  c ≥ min ((κ * t * x + s * y) / (κ * t + s))
    ((t * x + κ * s * y) / (t + κ * s))

def slopePlus (δ q t : ℝ) : ℝ := -δ - q + (1 + δ) * t
def slopeMinus (δ q t : ℝ) : ℝ := -δ - q - (1 - δ) * t

def branchIntegrand (δ q d t : ℝ) : ℝ :=
  Real.exp (slopePlus δ q t * d) + Real.exp (slopeMinus δ q t * d)

def branchMass (δ q d : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, branchIntegrand δ q d t

def signedMass (δ q d : ℝ) : ℝ :=
  if 0 ≤ d then branchMass δ q d else branchMass δ (-q) (-d)

def envelopePlus (δ q m d t : ℝ) : ℝ := m + slopePlus δ q t * d
def envelopeMinus (δ q m d t : ℝ) : ℝ := m + slopeMinus δ q t * d

def densityMass (u v : ℝ → ℝ) (remainder : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, Real.exp (u t) + Real.exp (v t)) + remainder

/- Every positive-likelihood full density restricts to these profiles on the
two sampled arms. All other ray lengths contribute `remainder ≥ 0`.
The cross-ray condition is imposed at EVERY pair of positive radii, not only
at the observations. Finite concave upper-semicontinuous logs are continuous
on these compact supported intervals. -/
structure TwoArmProfile (κ q m d : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  remainder : ℝ
  remainder_nonneg : 0 ≤ remainder
  u_cont : ContinuousOn u (Icc 0 1)
  v_cont : ContinuousOn v (Icc 0 1)
  u_conc : ConcaveOn ℝ (Icc 0 1) u
  v_conc : ConcaveOn ℝ (Icc 0 1) v
  origin : u 0 = v 0
  u_one : u 1 = m + (1 - q) * d
  v_one : v 1 = m - (1 + q) * d
  bend : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
    SecantBound κ (u 0) (u s) (v t) s t

def FeasibleHeight (κ q m d : ℝ) : Prop :=
  ∃ P : TwoArmProfile κ q m d, densityMass P.u P.v P.remainder = 1

def LikelihoodOptimal (κ q m d : ℝ) : Prop :=
  FeasibleHeight κ q m d ∧
    ∀ m' d', FeasibleHeight κ q m' d' → m' ≤ m

def RaySecants {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) : Set ℝ :=
  {a | ∃ t ∈ Ioc (0 : ℝ) (R i), a = (u i t - u i 0) / t}

def RayShape {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  (∀ i, ConcaveOn ℝ (Icc (0 : ℝ) (R i)) (u i)) ∧ (∀ i j, u i 0 = u j 0)

def StarBent {ι : Type*} (κ : ℝ) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ BentFamily κ (RaySecants R u)

def StarScaled {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (r : ι) (R : ι → ℝ) (u : ι → ℝ → ℝ) : Prop :=
  RayShape R u ∧ ScaledFamily κ r (RaySecants R u)

def sourceRadii (i : Fin 3) : ℝ := if i = 2 then 0 else 1

def sourceLogs {κ q m d : ℝ} (P : TwoArmProfile κ q m d) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then P.u t else if i = 1 then P.v t else P.u 0

def supportedDensity {ι : Type*} (R : ι → ℝ) (u : ι → ℝ → ℝ) (i : ι) (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) (R i) then Real.exp (u i t) else 0

theorem secant_bound_iff {κ c x y s t : ℝ} (hκ : 0 < κ)
    (hs : 0 < s) (ht : 0 < t) :
    SecantBound κ c x y s t ↔
      BendPair κ ((x - c) / s) ((y - c) / t) := by
  sorry

theorem bent_iff_union_scaled {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {S : ι → Set ℝ} (hκ : 1 ≤ κ) :
    BentFamily κ S ↔ ∃ r, ScaledFamily κ r S := by
  sorry

theorem pair_midpoint_counterexample {κ : ℝ} (hκ : 1 < κ) :
    BendPair κ κ (-1) ∧ BendPair κ (-1) κ ∧
      ¬ BendPair κ ((κ - 1) / 2) ((κ - 1) / 2) := by
  sorry

theorem star_exact_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} {u : ι → ℝ → ℝ} (hκ : 1 ≤ κ) :
    StarBent κ R u ↔ ∃ r, StarScaled κ r R u := by
  sorry

theorem star_scaled_convex {ι : Type*} [DecidableEq ι]
    {κ : ℝ} {r : ι} {R : ι → ℝ} :
    Convex ℝ {u : ι → ℝ → ℝ | StarScaled κ r R u} := by
  sorry

theorem optimal_over_star_union {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {R : ι → ℝ} (hκ : 1 ≤ κ)
    (score : (ι → ℝ → ℝ) → ℝ) (fits : ι → (ι → ℝ → ℝ))
    (hfits : ∀ r, StarScaled κ r R (fits r))
    (hopt : ∀ r u, StarScaled κ r R u → score u ≤ score (fits r))
    (rbest : ι) (hbest : ∀ r, score (fits r) ≤ score (fits rbest)) :
    StarBent κ R (fits rbest) ∧
      ∀ u, StarBent κ R u → score u ≤ score (fits rbest) := by
  sorry

theorem glue_first_piece {R S lam x y c z : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hlam : 0 ≤ lam) (hc : (S * x + R * y) / (R + S) ≤ c)
    (hz : (1 - lam * (R + S) / R) * x + (lam * (R + S) / R) * c ≤ z) :
    (1 - lam) * x + lam * y ≤ z := by
  sorry

theorem affine_star_iff {ι : Type*} (κ c : ℝ) (a : ι → ℝ) :
    StarBent κ (fun _ : ι => 1) (fun i t => c + a i * t) ↔
      ∀ i j, i ≠ j → BendPair κ (a i) (a j) := by
  sorry

theorem affine_star_nonconvex {κ : ℝ} (hκ : 1 < κ) :
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then κ else -1) * t) ∧
    StarBent κ (fun _ : Fin 2 => 1)
      (fun i t => (if i = 0 then -1 else κ) * t) ∧
    ¬ StarBent κ (fun _ : Fin 2 => 1)
      (fun _ t => ((κ - 1) / 2) * t) := by
  sorry

theorem mass_continuous (δ q : ℝ) : Continuous (branchMass δ q) := by
  sorry

theorem mass_pos (δ q d : ℝ) : 0 < branchMass δ q d := by
  sorry

theorem mass_linear_lower (δ q d : ℝ) :
    2 - (δ + 2 * q) * d ≤ branchMass δ q d := by
  sorry

theorem mass_quadratic_upper {δ q d : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hq : -1 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1 / 2) :
    branchMass δ q d ≤ 2 - (δ + 2 * q) * d + 8 * d ^ 2 := by
  sorry

theorem explicit_improvement {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) (hη : 0 < δ + 2 * q) :
    0 < (δ + 2 * q) / 16 ∧
      branchMass δ q ((δ + 2 * q) / 16) < 2 := by
  sorry

theorem mass_strictConvex {δ q : ℝ} (hq : q < 1) :
    StrictConvexOn ℝ univ (branchMass δ q) := by
  sorry

theorem mass_coercive_lower {δ q d : ℝ} (hδ : 0 ≤ δ)
    (hq : -1 < q) (hq' : q < 1) (hd : 0 ≤ d) :
    ((1 - q) / (2 * (1 + δ))) * (1 + ((1 - q) / 2) * d) ≤ branchMass δ q d := by
  sorry

theorem branch_min_exists_unique {δ q : ℝ} (hδ : 0 ≤ δ)
    (hq : -1 < q) (hq' : q < 1) :
    ∃! d, d ∈ Ici (0 : ℝ) ∧ IsMinOn (branchMass δ q) (Ici 0) d := by
  sorry

theorem branch_zero_min_iff {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) :
    IsMinOn (branchMass δ q) (Ici 0) 0 ↔ δ + 2 * q ≤ 0 := by
  sorry

theorem branch_positive_min {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : -1 < q) (hq' : q < 1) (hη : 0 < δ + 2 * q) :
    ∃ d, 0 < d ∧ IsMinOn (branchMass δ q) (Ici 0) d ∧
      branchMass δ q d < 2 := by
  sorry

theorem orientation_strict {δ q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    branchMass δ q d < branchMass δ (-q) d := by
  sorry

theorem profile_center_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d) :
    m + (-δ - q) * d ≤ P.u 0 := by
  sorry

theorem profile_envelope_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d)
    (P : TwoArmProfile κ q m d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    envelopePlus δ q m d t ≤ P.u t ∧ envelopeMinus δ q m d t ≤ P.v t := by
  sorry

theorem profile_mass_lower {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d) :
    Real.exp m * branchMass δ q d ≤ densityMass P.u P.v P.remainder := by
  sorry

theorem profile_likelihood_bound {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d)
    (hnorm : densityMass P.u P.v P.remainder = 1) :
    m ≤ -Real.log (branchMass δ q d) := by
  sorry

theorem profile_equality {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hd : 0 ≤ d) (P : TwoArmProfile κ q m d)
    (hnorm : densityMass P.u P.v P.remainder = 1)
    (hm : m = -Real.log (branchMass δ q d)) :
    P.remainder = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P.u t = envelopePlus δ q m d t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P.v t = envelopeMinus δ q m d t) := by
  sorry

theorem feasible_envelope {κ δ q d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) :
    FeasibleHeight κ q (-Real.log (signedMass δ q d)) d := by
  sorry

theorem feasible_bound {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (h : FeasibleHeight κ q m d) :
    m ≤ -Real.log (signedMass δ q d) := by
  sorry

theorem likelihood_optimal_iff {κ δ q m d : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) :
    LikelihoodOptimal κ q m d ↔
      IsMinOn (signedMass δ q) univ d ∧ m = -Real.log (signedMass δ q d) := by
  sorry

theorem weighted_loglikelihood (q m d : ℝ) :
    ((1 + q) / 2) * (m + (1 - q) * d) +
      ((1 - q) / 2) * (m - (1 + q) * d) = m := by
  sorry

theorem equal_weight_minimizers {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d, 0 < d ∧ ∀ x,
      IsMinOn (signedMass δ 0) univ x ↔ x = d ∨ x = -d := by
  sorry

theorem heavier_endpoint_unique {δ q : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hq : 0 < q) (hq' : q < 1) :
    ∃ d, 0 < d ∧ ∀ x, IsMinOn (signedMass δ q) univ x ↔ x = d := by
  sorry

theorem ordinary_equal_weights_unique :
    ∀ x, IsMinOn (signedMass 0 0) univ x ↔ x = 0 := by
  sorry

theorem equal_weight_complete {κ δ : ℝ} (hκ : 1 ≤ κ)
    (hrel : (κ + 1) * δ = κ - 1) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d m, 0 < d ∧ ∀ d' m', LikelihoodOptimal κ 0 m' d' ↔
      m' = m ∧ (d' = d ∨ d' = -d) := by
  sorry

theorem source_nonunique : ∃ m d : ℝ, 0 < d ∧
    LikelihoodOptimal 2 0 m d ∧ LikelihoodOptimal 2 0 m (-d) ∧ d ≠ -d := by
  sorry

theorem positive_arm_densities_differ {δ q m d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Real.exp (envelopeMinus δ q m d t) < Real.exp (envelopePlus δ q m d t) := by
  sorry

theorem source_logs_bent {κ q m d : ℝ} (hκ : 0 < κ) (P : TwoArmProfile κ q m d) :
    StarBent κ sourceRadii (sourceLogs P) := by
  sorry

theorem source_density_common_origin {κ q m d : ℝ} (P : TwoArmProfile κ q m d) :
    ∀ i j, supportedDensity sourceRadii (sourceLogs P) i 0 =
      supportedDensity sourceRadii (sourceLogs P) j 0 := by
  sorry

theorem source_density_zero_unused {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 0 < t) : supportedDensity sourceRadii (sourceLogs P) 2 t = 0 := by
  sorry

theorem source_density_zero_tail {κ q m d t : ℝ} (P : TwoArmProfile κ q m d)
    (ht : 1 < t) (i : Fin 3) : supportedDensity sourceRadii (sourceLogs P) i t = 0 := by
  sorry

theorem source_density_interval_mass {κ q m d : ℝ} (P : TwoArmProfile κ q m d)
    (hrem : P.remainder = 0) :
    (∫ t in (0 : ℝ)..1, supportedDensity sourceRadii (sourceLogs P) 0 t +
      supportedDensity sourceRadii (sourceLogs P) 1 t) = densityMass P.u P.v P.remainder := by
  sorry

end BentLikelihoodChallenge
