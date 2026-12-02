import Mathlib

namespace ClockJC

noncomputable section

open Polynomial
open scoped BigOperators

abbrev Weights := Fin 4 → ℕ

def triangle (x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ x ∧ x ≤ 1
def interior (x y : ℝ) : Prop := 0 < y ∧ y < x ∧ x < 1

def scaledProbability {R : Type*} [Ring R] (x y : R) : Fin 4 → R :=
  ![1 + 3*x^2 + 6*x*y + 6*x^2*y, 1 + 3*x^2 - 2*x*y - 2*x^2*y,
    1 - x^2 + 2*x*y - 2*x^2*y, 1 - x^2 - 2*x*y + 2*x^2*y]

def total (n : Weights) : ℕ := ∑ i, n i

def likelihood (n : Weights) (x y : ℝ) : ℝ :=
  ∏ i : Fin 4, scaledProbability x y i ^ n i

noncomputable def logLikelihood (n : Weights) (x y : ℝ) : ℝ :=
  ∑ i : Fin 4, (n i : ℝ) * Real.log (scaledProbability x y i)

def transition (x : ℝ) (a b : Fin 4) : ℝ :=
  (1 + (if a = b then 3 else -1) * x) / 4

def patternClass (a b c : Fin 4) : Fin 4 :=
  if a = b ∧ b = c then 0 else if a = b then 1 else if a = c ∨ b = c then 2 else 3

theorem site_probability (x y : ℝ) (a b c : Fin 4) :
    scaledProbability x y (patternClass a b c) =
      64 * ∑ z : Fin 4, transition x z a * transition x z b * transition y z c / 4 := by
  sorry

theorem smaller_cherry_strictly_worse (n : Weights) (shift : ℕ) (x y : ℝ)
    (ht : triangle x y) (hr : y < x) (hshift : 0 < shift ∧ shift ≤ n 2)
    (hpos : 0 < likelihood n x y) :
    likelihood n x y < likelihood ![n 0, n 1 + shift, n 2 - shift, n 3] x y := by
  sorry

def starScorePoly (n : Weights) (s : ℝ) : ℝ :=
  let a := 1 + 9*s^2 + 6*s^3
  let p := 1 + s + 2*s^2
  let q := 1 + 2*s
  9*(n 0 : ℝ)*(1-s^2)*p*q + ((n 1 + n 2 : ℕ) : ℝ)*(1-3*s)*a*q -
    3*(n 3 : ℝ)*a*p

def StarCandidate (n : Weights) (s : ℝ) : Prop :=
  s = 0 ∨ s = 1 ∨ (0 < s ∧ s < 1 ∧ starScorePoly n s = 0)

def edgeSquared (n : Weights) : ℝ :=
  max 0 ((4 * ((n 0 + n 1 : ℕ) : ℝ) - total n) / (3 * total n))

def pendantOptimum (n : Weights) : ℝ :=
  max 0 ((3 * (n 0 : ℝ) - n 1) / (3 * total n))

theorem star_candidates_dominate (n : Weights) (hN : 0 < total n)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ r, StarCandidate n r ∧ likelihood n s s ≤ likelihood n r r := by
  sorry

theorem outgroup_edge_optimum (n : Weights) (hN : 0 < total n)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    likelihood n x 0 ≤ likelihood n (Real.sqrt (edgeSquared n)) 0 := by
  sorry

theorem zero_pendant_edge_optimum (n : Weights) (hN : 0 < total n)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hcounts : n 2 + n 3 = 0) :
    likelihood n 1 y ≤ likelihood n 1 (pendantOptimum n) := by
  sorry

abbrev BiPoly := Polynomial (Polynomial ℝ)

noncomputable def evalAt (p : BiPoly) (x y : ℝ) : ℝ :=
  (p.map (Polynomial.evalRingHom x)).eval y

noncomputable def scorePoly (n : Weights) (xDirection : Bool) : BiPoly :=
  let x : BiPoly := Polynomial.C Polynomial.X
  let y : BiPoly := Polynomial.X
  let d : Fin 4 → BiPoly :=
    if xDirection then
      ![6*x+6*y+12*x*y, 6*x-2*y-4*x*y, -2*x+2*y-4*x*y, -2*x-2*y+4*x*y]
    else
      ![6*x+6*x^2, -2*x-2*x^2, 2*x-2*x^2, -2*x+2*x^2]
  let active : Finset (Fin 4) := Finset.univ.filter fun i => 0 < n i
  ∑ i ∈ active, (n i : BiPoly) * d i *
    ∏ j ∈ active.erase i, scaledProbability x y j

noncomputable def IsCritical (n : Weights) (x y : ℝ) : Prop :=
  evalAt (scorePoly n true) x y = 0 ∧ evalAt (scorePoly n false) x y = 0

theorem fiber_strict_concavity (n : Weights) (hN : 0 < total n)
    (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictConcaveOn ℝ (Set.Icc 0 x) (logLikelihood n x) := by
  sorry

/-- Algebraic data obtained from a gcd, the quotient resultant, and the two edge polynomials. -/
structure ProjectionCertificate (n : Weights) where
  cuts : Polynomial ℝ
  common : BiPoly
  quotientX : BiPoly
  quotientY : BiPoly
  cuts_nonzero : cuts ≠ 0
  xFactor : scorePoly n true = common * quotientX
  yFactor : scorePoly n false = common * quotientY
  quotientRoots : ∀ x y, evalAt quotientX x y = 0 → evalAt quotientY x y = 0 → cuts.eval x = 0
  leftRoots : ∀ x, evalAt (scorePoly n false) x 0 = 0 → cuts.eval x = 0
  rightRoots : ∀ x, evalAt (scorePoly n false) x x = 0 → cuts.eval x = 0

def CoversCuts (projection : Polynomial ℝ) (samples : Set ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, projection.eval x = 0 → x ∈ samples) ∧
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, projection.eval x ≠ 0 →
    ∃ s ∈ samples, s ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Set.Icc (min x s) (max x s), projection.eval u ≠ 0)

theorem critical_values_represented (n : Weights) (hN : 0 < total n)
    (cert : ProjectionCertificate n) (samples : Set ℝ) (hs : CoversCuts cert.cuts samples)
    (x y : ℝ) (hi : interior x y) (hc : IsCritical n x y) :
    ∃ x' ∈ samples, ∃ y', interior x' y' ∧ IsCritical n x' y' ∧
      likelihood n x' y' = likelihood n x y := by
  sorry

def Candidate (n : Weights) (samples : Set ℝ) (x y : ℝ) : Prop :=
  (x = y ∧ StarCandidate n x) ∨ (y = 0 ∧ x = Real.sqrt (edgeSquared n)) ∨
  (x = 1 ∧ n 2 + n 3 = 0 ∧ y = pendantOptimum n) ∨
  (x ∈ samples ∧ interior x y ∧ IsCritical n x y)

def GlobalOptimum (n : Weights) (x y : ℝ) : Prop :=
  triangle x y ∧ ∀ u v, triangle u v → likelihood n u v ≤ likelihood n x y

def ProjectionReady (n : Weights) (samples : Set ℝ) : Prop :=
  (∃ cert : ProjectionCertificate n, CoversCuts cert.cuts samples) ∨
  (∀ x : ℝ, evalAt (scorePoly n false) x 0 = 0) ∨
  (∀ x : ℝ, evalAt (scorePoly n false) x x = 0)

theorem finite_trial_count (p : Polynomial ℝ) (hp : p ≠ 0) (hd : p.natDegree ≤ 72) :
    ∃ samples : Finset ℝ, samples.card ≤ 145 ∧ CoversCuts p (samples : Set ℝ) := by
  sorry

theorem global_candidate_exists (n : Weights) (hN : 0 < total n) (samples : Set ℝ)
    (hproj : ProjectionReady n samples) :
    ∃ x y, Candidate n samples x y ∧ GlobalOptimum n x y := by
  sorry

/-- A maximum on any stratum has a representative with the same value and attainment flags. -/
theorem candidate_represents_maximum (n : Weights) (hN : 0 < total n)
    (samples : Set ℝ)
    (hproj : ProjectionReady n samples)
    (x y : ℝ) (hmax : GlobalOptimum n x y) :
    ∃ u v, Candidate n samples u v ∧ GlobalOptimum n u v ∧
      likelihood n u v = likelihood n x y ∧ (u = v ↔ x = y) ∧ (0 < v ↔ 0 < y) := by
  sorry

theorem inward_star_derivative (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun e : ℝ => logLikelihood n (s+e) (s-2*e)) 0 =
      4*s*(3 * (n 1 : ℝ) - (n 1 : ℝ) - (n 2 : ℝ)) / scaledProbability s s 1 := by
  sorry

theorem interior_star_improvement (n : Weights) (s : ℝ)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hc : n 1 + n 2 < 3 * n 1) :
    ∃ x y, interior x y ∧ likelihood n s s < likelihood n x y := by
  sorry

theorem saturated_star_sufficient (n : Weights)
    (ha : 16 * n 0 ≤ total n)
    (hb : 4 * (n 0 + n 1) ≤ total n)
    (ho : 4 * (2 * n 0 + n 2) ≤ 2 * total n) :
    GlobalOptimum n 0 0 := by
  sorry

def realLogLikelihood (a b c d x y : ℝ) : ℝ :=
  a * Real.log (scaledProbability x y 0) + b * Real.log (scaledProbability x y 1) +
    c * Real.log (scaledProbability x y 2) + d * Real.log (scaledProbability x y 3)

def starThreshold (a s d m : ℝ) : EReal :=
  sInf {r : EReal | ∃ x y, interior x y ∧
    r = ((m - a * Real.log (scaledProbability x y 0) -
      s * Real.log (scaledProbability x y 2) -
      d * Real.log (scaledProbability x y 3)) /
      Real.log (scaledProbability x y 1 / scaledProbability x y 2) : ℝ)}

theorem real_slice_threshold (a b s d m : ℝ) :
    (∃ x y, interior x y ∧ m < realLogLikelihood a b (s-b) d x y) ↔
      starThreshold a s d m < (b : EReal) := by
  sorry

end

end ClockJC
