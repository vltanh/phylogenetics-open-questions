import Mathlib

noncomputable section

namespace IndelProfileChallenge
open Filter Set
open scoped Topology

/-- The signed diagonal coefficient without the substitution contrast. -/
def diagonal (rho b : ℝ) : ℝ := rho - (rho + 1) * b

/-- Exact finite word recurrence, with an arbitrary fixed contrast matrix. -/
def kernel {α : Type*} (b a c : ℝ) (R : α → α → ℝ) : List α → List α → ℝ
  | [], [] => 1
  | x :: xs, [] => b * kernel b a c R xs []
  | [], y :: ys => b * kernel b a c R [] ys
  | x :: xs, y :: ys =>
      b * kernel b a c R xs (y :: ys) +
      b * kernel b a c R (x :: xs) ys +
      (a + c * R x y) * kernel b a c R xs ys
termination_by xs ys => xs.length + ys.length

/-- Joint likelihood divided by the positive product of observed base frequencies. -/
def likelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * kernel b (diagonal rho b) c R x y

/-- exp(-(mu-lambda)t), expressed in rho=lambda/mu and b=lambda*beta(t). -/
def decay (rho b : ℝ) : ℝ := (rho - b) / (rho * (1 - b))

/-- Survival probability of the original mortal link. -/
def survival (rho b : ℝ) : ℝ :=
  Real.exp (Real.log (decay rho b) / (1 - rho))

/-- The scalar c equals this quantity times the free substitution-mixture parameter. -/
def contrastCap (rho b : ℝ) : ℝ := rho * survival rho b * (1 - b)

def Admissible (rho b c : ℝ) : Prop :=
  0 < rho ∧ rho < 1 ∧ 0 < b ∧ b < rho ∧ 0 < c ∧ c < contrastCap rho b

abbrev Parameter := ℝ × ℝ × ℝ

def feasible : Set Parameter := {v | Admissible v.1 v.2.1 v.2.2}

def pointLikelihood {α : Type*} (R : α → α → ℝ) (x y : List α)
    (v : Parameter) : ℝ := likelihood R x y v.1 v.2.1 v.2.2

/-- Exact scaling curve; its domain contains a neighborhood of 1 at an interior point. -/
def scaledRho (rho b s : ℝ) : ℝ :=
  (s ^ 2 * diagonal rho b + s * b) / (1 - s * b)

def scalePoint (rho b c s : ℝ) : Parameter :=
  (scaledRho rho b s, s * b, s ^ 2 * c)

/-- Polynomial likelihood on the scaling curve, including its normalization. -/
def scalePolynomial (N : ℕ) (rho b H s : ℝ) : ℝ :=
  H * s ^ N * (1 - 2 * b * s - diagonal rho b * s ^ 2)

/-- The source's TKF91 insertion/deletion-ratio rule for total length N. -/
def calibratedRatio (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 2)

/-- One original residue, k+1 descendant residues; C is the total substitution contrast. -/
def oneRow (k : ℕ) (rho b p C : ℝ) : ℝ :=
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b))

/-- Sum over the extinct, surviving, and deleted-nonempty mortal-link cases. -/
def lineageSum (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (1 - rho) * rho *
    ((1 - b) * b ^ (k + 2) / rho +
      (1 - b) ^ 2 * b ^ k *
        (((k : ℝ) + 1) * (1 - p - b / rho) + p * ∑ j, ratios j))

def totalContrast (k : ℕ) (ratios : Fin (k + 1) → ℝ) : ℝ :=
  (∑ j, ratios j) - ((k : ℝ) + 1)

/-- Direction drho=1, db=v which eliminates all length-only first variation at rho=N/(N+2). -/
def correctionB (rho b : ℝ) : ℝ :=
  b * (1 - b) / (2 * rho - (rho + 1) * b)

/-- Classical logarithmic-mean remainder; negative for 0<u<1. -/
def logRemainder (u : ℝ) : ℝ := Real.log u + 2 * (1 - u) / (1 + u)

/-- Logarithmic derivative of survival along drho=1, db=v. -/
def survivalScore (rho b v : ℝ) : ℝ :=
  Real.log (decay rho b) / (1 - rho) ^ 2 +
    ((1 - v) / (rho - b) - 1 / rho + v / (1 - b)) / (1 - rho)

/-- Literal product-rule first variation of oneRow along (1,v,p*S). -/
def oneRowScore (k : ℕ) (rho b p C v S : ℝ) : ℝ :=
  (-(1 - b) * b ^ k - (1 - rho) * v * b ^ k +
      (1 - rho) * (1 - b) * (k : ℝ) * b ^ k * v / b) *
    (((k : ℝ) + 1) * rho * (1 - b) - ((k : ℝ) + 1) * b +
      ((k : ℝ) + 2) * b ^ 2 + C * rho * p * (1 - b)) +
  (1 - rho) * (1 - b) * b ^ k *
    (((k : ℝ) + 1) * (1 - b) - ((k : ℝ) + 1) * rho * v -
      ((k : ℝ) + 1) * v + 2 * ((k : ℝ) + 2) * b * v +
      C * (p * (1 - b) + rho * p * S * (1 - b) - rho * p * v))

/-- Pooled empirical frequency of the one-residue row's letter. -/
def pooledFrequency (m h : ℝ) : ℝ := (h + 1) / (m + 1)

def empiricalContrast (m h e : ℝ) : ℝ :=
  e * (h / pooledFrequency m h - m)

/-- The physical two-coordinate indel domain when substitution is held fixed. -/
def indelDomain : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < z.1}

def conditionalLikelihood (k : ℕ) (C : ℝ) (z : ℝ × ℝ) : ℝ :=
  oneRow k z.1 z.2 (survival z.1 z.2) C

def conditionalCurve (rho b z : ℝ) : ℝ × ℝ :=
  (rho + z, b + correctionB rho b * z)


/- The following holes are intentional challenge targets only. -/

theorem kernel_homogeneous {α : Type*} (R : α → α → ℝ) (x y : List α)
    (b a c s : ℝ) :
    kernel (s * b) (s ^ 2 * a) (s ^ 2 * c) R x y =
      s ^ (x.length + y.length) * kernel b a c R x y := by
  sorry

theorem likelihood_scale {α : Type*} (R : α → α → ℝ) (x y : List α)
    (rho b c s : ℝ) (h : 1 - s * b ≠ 0) :
    pointLikelihood R x y (scalePoint rho b c s) =
      scalePolynomial (x.length + y.length) rho b
        (kernel b (diagonal rho b) c R x y) s := by
  sorry

theorem scalePolynomial_derivative (N : ℕ) (rho b H : ℝ) :
    HasDerivAt (scalePolynomial N rho b H)
      (H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho)) 1 := by
  sorry

theorem scale_stationary_iff (N : ℕ) (rho b H : ℝ) (hb : b ≠ 1) (hH : H ≠ 0) :
    H * (1 - b) * ((N : ℝ) * (1 - rho) - 2 * rho) = 0 ↔
      rho = calibratedRatio N := by
  sorry

theorem decay_bounds {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < decay rho b ∧ decay rho b < 1 := by
  sorry

theorem physical_time_pos {rho b : ℝ} (hr : 0 < rho) (hr1 : rho < 1)
    (hb : 0 < b) (hbr : b < rho) :
    0 < -Real.log (decay rho b) / (1 - rho) := by
  sorry

theorem scalePoint_eventually_feasible {rho b c : ℝ}
    (h : Admissible rho b c) :
    ∀ᶠ s in 𝓝 (1 : ℝ), scalePoint rho b c s ∈ feasible := by
  sorry

theorem interior_local_max_ratio {α : Type*} (R : α → α → ℝ) (x y : List α)
    {rho b c : ℝ} (h : Admissible rho b c)
    (hL : likelihood R x y rho b c ≠ 0)
    (hm : IsLocalMaxOn (pointLikelihood R x y) feasible (rho, b, c)) :
    rho = calibratedRatio (x.length + y.length) := by
  sorry

theorem lineageSum_eq_oneRow (k : ℕ) (rho b p : ℝ) (ratios : Fin (k + 1) → ℝ)
    (hr : rho ≠ 0) :
    lineageSum k rho b p ratios = oneRow k rho b p (totalContrast k ratios) := by
  sorry

theorem logRemainder_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logRemainder u < 0 := by
  sorry

theorem survival_direction_derivative {rho b : ℝ} (hr0 : 0 < rho) (hr1 : rho < 1)
    (hb0 : 0 < b) (hbr : b < rho) (v : ℝ) :
    HasDerivAt (fun z => survival (rho + z) (b + v * z))
      (survival rho b * survivalScore rho b v) 0 := by
  sorry

theorem oneRow_direction_derivative (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) (C v : ℝ) :
    HasDerivAt
      (fun z => oneRow k (rho + z) (b + v * z)
        (survival (rho + z) (b + v * z)) C)
      (oneRowScore k rho b (survival rho b) C v (survivalScore rho b v)) 0 := by
  sorry

theorem oneRow_score_identity (k : ℕ) {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (p C : ℝ) :
    oneRowScore k rho b p C (correctionB rho b)
        (survivalScore rho b (correctionB rho b)) =
      C * (rho * p * (1 - b) ^ 2 * b ^ k / (1 - rho)) *
        logRemainder (decay rho b) := by
  sorry

theorem oneRow_score_ne_zero (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    oneRowScore k rho b (survival rho b) C (correctionB rho b)
      (survivalScore rho b (correctionB rho b)) ≠ 0 := by
  sorry

theorem oneRow_not_local_max (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMax
      (fun z => oneRow k (rho + z) (b + correctionB rho b * z)
        (survival (rho + z) (b + correctionB rho b * z)) C) 0 := by
  sorry

theorem conditionalCurve_eventually_physical {rho b : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho) :
    ∀ᶠ z in 𝓝 (0 : ℝ), conditionalCurve rho b z ∈ indelDomain := by
  sorry

theorem oneRow_not_local_max_on (k : ℕ) {rho b C : ℝ} (hr0 : 0 < rho)
    (hr1 : rho < 1) (hb0 : 0 < b) (hbr : b < rho)
    (hcal : rho = calibratedRatio (k + 2)) (hC : C ≠ 0) :
    ¬IsLocalMaxOn (conditionalLikelihood k C) indelDomain (rho, b) := by
  sorry

theorem empiricalContrast_formula {m h e : ℝ} (hm : m + 1 ≠ 0) (hh : h + 1 ≠ 0) :
    empiricalContrast m h e = e * (h - m) / (h + 1) := by
  sorry

theorem empiricalContrast_neg {m h e : ℝ} (hh0 : 0 ≤ h) (hhm : h < m) (he : 0 < e) :
    empiricalContrast m h e < 0 := by
  sorry

theorem conditional_witness_survival :
    survival (3 / 5) (11 / 35) = (3125 / 7776 : ℝ) := by
  sorry

theorem conditional_witness_gap :
    oneRow 1 (3 / 5) (11 / 35) (3125 / 7776) (-1 / 4) -
      (1 - (3 / 5 : ℝ)) ^ 2 * (3 / 5) ^ 3 = 56311 / 13505625 := by
  sorry

end IndelProfileChallenge
