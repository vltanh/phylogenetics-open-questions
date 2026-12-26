import Mathlib

noncomputable section

set_option autoImplicit false

namespace HoldoutCertificateChallenge

open scoped BigOperators

abbrev Vec (d : ℕ) := Fin d → ℝ

structure AlignmentExample (d : ℕ) where
  pathCount : ℕ
  features : Fin pathCount → Vec d
  allowed : Finset (Fin pathCount)
  allowedNonempty : allowed.Nonempty

def dot {d : ℕ} (a b : Vec d) : ℝ := ∑ j, a j * b j

def plus {d : ℕ} (a b : Vec d) : Vec d := fun j => a j + b j

def sub {d : ℕ} (a b : Vec d) : Vec d := fun j => a j - b j

def smul {d : ℕ} (t : ℝ) (a : Vec d) : Vec d := fun j => t * a j

def unit {d : ℕ} (j : Fin d) : Vec d := fun k => if k = j then 1 else 0

def scaledNorm {d : ℕ} (M a : Vec d) : ℝ := Real.sqrt (∑ j, M j * (a j)^2)

def dualNorm {d : ℕ} (M a : Vec d) : ℝ := Real.sqrt (∑ j, (a j)^2 / M j)

def euclideanNorm {d : ℕ} (a : Vec d) : ℝ := scaledNorm (fun _ => 1) a

def partition {d : ℕ} (e : AlignmentExample d)
    (paths : Finset (Fin e.pathCount)) (w : Vec d) : ℝ :=
  ∑ a ∈ paths, Real.exp (dot w (e.features a))

def exampleLoss {d : ℕ} («example» : AlignmentExample d) (w : Vec d) : ℝ :=
  Real.log (partition «example» Finset.univ w) -
    Real.log (partition «example» «example».allowed w)

def totalLoss {d n : ℕ} (examples : Fin n → AlignmentExample d) (w : Vec d) : ℝ :=
  ∑ i, exampleLoss (examples i) w

def objective {d n : ℕ} (training : Fin n → AlignmentExample d)
    (c w : Vec d) : ℝ :=
  totalLoss training w + (∑ j, c j * (w j)^2) / 2

def Minimizer {d : ℕ} (f : Vec d → ℝ) (w : Vec d) : Prop :=
  ∀ u, f w ≤ f u

def grad {d : ℕ} (f : Vec d → ℝ) (w : Vec d) : Vec d := fun j =>
  deriv (fun t : ℝ => f (plus w (smul t (unit j)))) 0

def second {d : ℕ} (f : Vec d → ℝ) (w v : Vec d) : ℝ :=
  deriv (deriv (fun t : ℝ => f (plus w (smul t v)))) 0

structure Widths {d : ℕ} («example» : AlignmentExample d) where
  full : Vec d
  valid : Vec d
  fullNonneg : ∀ j, 0 ≤ full j
  validNonneg : ∀ j, 0 ≤ valid j
  fullBound : ∀ a b j, |«example».features a j - «example».features b j| ≤ full j
  validBound : ∀ a ∈ «example».allowed, ∀ b ∈ «example».allowed, ∀ j,
    |«example».features a j - «example».features b j| ≤ valid j

def oddsUpper {d : ℕ} {e : AlignmentExample d} (width : Widths e) (R : ℝ) : ℝ :=
  ((e.pathCount : ℝ) - (e.allowed.card : ℝ)) / (e.allowed.card : ℝ) *
    Real.exp (R * ∑ j, width.full j)

def badMassUpper {d : ℕ} {e : AlignmentExample d} (width : Widths e) (R : ℝ) : ℝ :=
  oddsUpper width R / (1 + oddsUpper width R)

def negativeCurvature {d n : ℕ} {examples : Fin n → AlignmentExample d}
    (width : ∀ i, Widths (examples i)) (R : ℝ) : Vec d := fun j =>
  (∑ i, badMassUpper (width i) R * (∑ k, (width i).valid k) * (width i).valid j) / 4

def holdoutCurvature {d n : ℕ} {examples : Fin n → AlignmentExample d}
    (width : ∀ i, Widths (examples i)) : Vec d := fun j =>
  (∑ i, (∑ k, (width i).full k) * (width i).full j) / 4

def radius {d n : ℕ} (training : Fin n → AlignmentExample d)
    (anchor : Vec d) (minimumPenalty : ℝ) : ℝ :=
  max (euclideanNorm anchor) (Real.sqrt (2 * totalLoss training (fun _ => 0) / minimumPenalty))

def lowerCurvature {d n : ℕ} {training : Fin n → AlignmentExample d}
    (width : ∀ i, Widths (training i)) (anchor lower : Vec d) (minimumPenalty : ℝ) : Vec d :=
  sub lower (negativeCurvature width (radius training anchor minimumPenalty))

def residualEnvelope {d n : ℕ} (training : Fin n → AlignmentExample d)
    (anchor lower upper : Vec d) : Vec d := fun j =>
  max |grad (totalLoss training) anchor j + lower j * anchor j|
    |grad (totalLoss training) anchor j + upper j * anchor j|

def outerError {d n : ℕ} (holdout : Fin n → AlignmentExample d)
    (anchor M : Vec d) (rho K : ℝ) : ℝ :=
  rho * dualNorm M (grad (totalLoss holdout) anchor) + rho^2 * K / 2


open scoped BigOperators

/-- Radius containing every global inner minimizer. -/
theorem minimizerRadius {d nt : ℕ} (training : Fin nt → AlignmentExample d)
    (c w z : Vec d) (minimumPenalty : ℝ)
    (hpos : 0 < minimumPenalty) (hmin : ∀ j, minimumPenalty ≤ c j)
    (hw : Minimizer (objective training c) w) :
    euclideanNorm w ≤ radius training z minimumPenalty := by
  sorry

/-- Odds bound on the path mass excluded by the annotation. -/
theorem excludedMass {d : ℕ} («example» : AlignmentExample d)
    (width : Widths «example») (R : ℝ) (w : Vec d)
    (hR : 0 ≤ R) (hw : euclideanNorm w ≤ R) :
    1 - partition «example» «example».allowed w / partition «example» Finset.univ w ≤
      badMassUpper width R := by
  sorry

/-- Directional training curvature bound from the conditional covariance. -/
theorem lossCurvature {d nt : ℕ} (training : Fin nt → AlignmentExample d)
    (width : ∀ i, Widths (training i)) (R : ℝ) (w v : Vec d)
    (hR : 0 ≤ R) (hw : euclideanNorm w ≤ R) :
    -(∑ j, negativeCurvature width R j * (v j)^2) ≤
      second (totalLoss training) w v := by
  sorry

/-- Global two-sided directional curvature for the validation objective. -/
theorem validationCurvature {d nh : ℕ} (holdout : Fin nh → AlignmentExample d)
    (width : ∀ i, Widths (holdout i)) (w v : Vec d) :
    |second (totalLoss holdout) w v| ≤
      ∑ j, holdoutCurvature width j * (v j)^2 := by
  sorry

/-- Every penalty in the box has a unique inner minimizer in the same score enclosure. -/
theorem uniformHoldoutEnclosure {d nt nh : ℕ}
    (training : Fin nt → AlignmentExample d) (holdout : Fin nh → AlignmentExample d)
    (trainWidth : ∀ i, Widths (training i)) (holdWidth : ∀ i, Widths (holdout i))
    (anchor lower upper : Vec d) (minimumPenalty K : ℝ)
    (hpenalty : 0 < minimumPenalty) (hmin : ∀ j, minimumPenalty ≤ lower j)
    (hcurvature : ∀ j, 0 < lowerCurvature trainWidth anchor lower minimumPenalty j)
    (hK : ∀ j, holdoutCurvature holdWidth j /
      lowerCurvature trainWidth anchor lower minimumPenalty j ≤ K) :
    ∀ c : Vec d, (∀ j, lower j ≤ c j ∧ c j ≤ upper j) →
      let M := lowerCurvature trainWidth anchor lower minimumPenalty
      let rho := dualNorm M (residualEnvelope training anchor lower upper)
      ∃ w : Vec d, Minimizer (objective training c) w ∧
        (∀ other, Minimizer (objective training c) other → other = w) ∧
        scaledNorm M (sub w anchor) ≤ rho ∧
        |totalLoss holdout w - totalLoss holdout anchor| ≤ outerError holdout anchor M rho K := by
  sorry

/-- A cover whose intervals all have width at most epsilon bounds validation regret. -/
theorem certifiedCover {P : Type} {k : ℕ}
    (box : Fin k → Set P) (domain : Set P) (score : P → ℝ)
    (lo hi : Fin k → ℝ) (epsilon : ℝ) (chosen : Fin k) (candidate : P)
    (hcover : ∀ x ∈ domain, ∃ j, x ∈ box j)
    (hinterval : ∀ j x, x ∈ box j → lo j ≤ score x ∧ score x ≤ hi j)
    (hwidth : ∀ j, hi j - lo j ≤ epsilon)
    (hchoose : ∀ j, hi chosen ≤ hi j) (hmem : candidate ∈ box chosen) :
    ∀ x ∈ domain, score candidate ≤ score x + epsilon := by
  sorry

end HoldoutCertificateChallenge
