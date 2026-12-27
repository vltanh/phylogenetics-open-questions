import Mathlib

noncomputable section

set_option autoImplicit false

namespace HoldoutCertificate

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

end HoldoutCertificate
