import Mathlib

open scoped BigOperators
noncomputable section

namespace CladeLaws

inductive PlaneTree where
  | leaf
  | fork (left right : PlaneTree)
  deriving DecidableEq

namespace PlaneTree

def leaves : PlaneTree → ℕ
  | .leaf => 1
  | .fork a b => a.leaves + b.leaves

def clades (m : ℕ) : PlaneTree → ℕ
  | .leaf => if m = 1 then 1 else 0
  | .fork a b => a.clades m + b.clades m + if a.leaves + b.leaves = m then 1 else 0

/-- List entries correspond to distinct choices of a leaf to split. -/
def growth : PlaneTree → List PlaneTree
  | .leaf => [.fork .leaf .leaf]
  | .fork a b => (a.growth.map (fun a' => .fork a' b)) ++
      (b.growth.map (fun b' => .fork a b'))

end PlaneTree

/-- Multiplicities retain every ranked plane history. -/
def histories : ℕ → List PlaneTree
  | 0 => []
  | 1 => [.leaf]
  | n + 2 => (histories (n + 1)).flatMap PlaneTree.growth

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Profile (d : ℕ) := Fin d → ℤ

def valid {d : ℕ} (marks : Fin d → ℕ) : Prop :=
  Function.Injective marks ∧ ∀ j, 2 ≤ marks j

def profile {d : ℕ} (marks : Fin d → ℕ) (tree : PlaneTree) : Profile d :=
  fun j => tree.clades (marks j)

/-- Each leaf-splitting history has probability 1/(n-1)!. -/
def mass {d : ℕ} (marks : Fin d → ℕ) (n : ℕ) (c : Profile d) : ℝ :=
  (((histories n).filter (fun t => decide (profile marks t = c))).length : ℝ) /
    ((n - 1).factorial : ℝ)

def pgf {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  ((histories n).map (fun t => ∏ j, z j ^ t.clades (marks j))).sum /
    (n - 1).factorial

def rootMarker {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∏ j, if marks j = n then z j else 1

def daughterConvolution {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (n - 1), pgf marks z (a + 1) * pgf marks z (n - (a + 1))

def correctionCoefficient {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) (k : ℕ) : ℂ :=
  ∑ j, if marks j = k + 2 then
    (z j - 1) * daughterConvolution marks z (k + 2) else 0

/-- Coefficients of the solution of U'' + R U = 0. -/
def kernelCoefficient {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -1
  | n + 2 =>
      -(∑ i ∈ Finset.range (n + 1),
        correctionCoefficient marks z i * kernelCoefficient marks z (n - i)) /
          ((n + 2 : ℂ) * (n + 1 : ℂ))
  termination_by n => n
  decreasing_by omega

def kernel {d : ℕ} (marks : Fin d → ℕ) (theta : Fin d → ℂ) (x : ℂ) : ℂ :=
  ∑' k, kernelCoefficient marks (fun j => Complex.exp (theta j)) k * x ^ k

def mgf {d : ℕ} (marks : Fin d → ℕ) (n : ℕ) (theta : Fin d → ℂ) : ℂ :=
  pgf marks (fun j => Complex.exp (theta j)) n

/-- A locally analytic choice of the unique simple zero in a fixed disk. -/
structure Pole {d : ℕ} (marks : Fin d → ℕ) where
  rho : (Fin d → ℂ) → ℂ
  radius : ℝ
  epsilon : ℝ
  radius_gt_one : 1 < radius
  epsilon_pos : 0 < epsilon
  rho_zero : rho 0 = 1
  analytic : ∀ theta, ‖theta‖ < epsilon → AnalyticAt ℂ rho theta
  inside : ∀ theta, ‖theta‖ < epsilon → ‖rho theta‖ < radius
  unique : ∀ theta, ‖theta‖ < epsilon → ∀ x, ‖x‖ < radius →
    (kernel marks theta x = 0 ↔ x = rho theta)
  simple : ∀ theta, ‖theta‖ < epsilon → deriv (kernel marks theta) (rho theta) ≠ 0

def realRate {d : ℕ} {marks : Fin d → ℕ} (pole : Pole marks) (theta : Point d) : ℝ :=
  (-Complex.log (pole.rho (fun j => theta j))).re

def basisVector {d : ℕ} (axis : Fin d) : Point d :=
  fun j => if j = axis then 1 else 0

def multiDerivative {d k : ℕ} (f : Point d → ℝ) (axes : Fin k → Fin d) (x : Point d) : ℝ :=
  iteratedFDeriv ℝ k f x (fun j => basisVector (axes j))

def gradient {d : ℕ} (f : Point d → ℝ) (x : Point d) : Point d :=
  fun j => fderiv ℝ f x (basisVector j)

def hessian {d : ℕ} (f : Point d → ℝ) (x : Point d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => iteratedFDeriv ℝ 2 f x ![basisVector i, basisVector j]

def dot {d : ℕ} (x y : Point d) : ℝ :=
  ∑ j, x j * y j

def realProfile {d : ℕ} (c : Profile d) : Point d :=
  fun j => c j

def saddleValue {d : ℕ} {marks : Fin d → ℕ} (pole : Pole marks)
    (n : ℕ) (c : Profile d) (theta : Point d) : ℝ :=
  Real.exp ((n : ℝ) * realRate pole theta - dot theta (realProfile c)) /
    (Real.rpow (2 * Real.pi * n) ((d : ℝ) / 2) *
      Real.sqrt (hessian (realRate pole) theta).det)

def normalDensity {d : ℕ} (sigma : Matrix (Fin d) (Fin d) ℝ) (x : Point d) : ℝ :=
  Real.exp (-dot x ((sigma⁻¹).mulVec x) / 2) /
    (Real.rpow (2 * Real.pi) ((d : ℝ) / 2) * Real.sqrt sigma.det)

theorem exact_pgf {d : ℕ} (marks : Fin d → ℕ) (z : Fin d → ℂ) :
    pgf marks z 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n →
    ((n : ℂ) - 1) * pgf marks z n =
      rootMarker marks z n * daughterConvolution marks z n := by
  sorry

theorem riccati_coefficient {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (z : Fin d → ℂ) (n : ℕ) :
    (n + 1 : ℂ) * pgf marks z (n + 2) =
      (∑ i ∈ Finset.range (n + 1), pgf marks z (i + 1) * pgf marks z (n - i + 1)) +
      correctionCoefficient marks z n := by
  sorry

theorem pole_exists {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks) :
    Nonempty (Pole marks) := by
  sorry

theorem uniform_pole_estimate {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (pole : Pole marks) :
    ∃ e A q : ℝ, 0 < e ∧ e < pole.epsilon ∧ 0 < A ∧ 0 < q ∧ q < 1 ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ theta : Fin d → ℂ, ‖theta‖ < e →
        ‖Complex.log (mgf marks n theta / (pole.rho theta)⁻¹ ^ n)‖ ≤ A * q ^ n := by
  sorry

theorem exact_cumulant {d k : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (pole : Pole marks) (axes : Fin k → Fin d) (hk : 0 < k) (n : ℕ)
    (hn : (∑ j, marks (axes j)) < n) :
    multiDerivative (fun theta => Real.log (mgf marks n (fun j => theta j)).re) axes 0 =
      n * multiDerivative (realRate pole) axes 0 := by
  sorry

theorem full_lattice_differences {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (maxSize : ℕ) (hmax : ∀ j, marks j ≤ maxSize) (axis : Fin d) :
    ∃ a b : PlaneTree, a ∈ histories (2 * maxSize + 1) ∧ b ∈ histories (2 * maxSize + 1) ∧
      ∀ j, profile marks a j - profile marks b j = if j = axis then 1 else 0 := by
  sorry

theorem positive_covariance {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (pole : Pole marks) :
    let sigma := hessian (realRate pole) 0
    ∀ x : Point d, x ≠ 0 → 0 < dot x (sigma.mulVec x) := by
  sorry

theorem uniform_local_limit {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (pole : Pole marks) :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ c : Profile d,
      |Real.rpow n ((d : ℝ) / 2) * mass marks n c -
        normalDensity (hessian (realRate pole) 0)
          (fun j => (realProfile c j - n * gradient (realRate pole) 0 j) / Real.sqrt n)| ≤
        A / Real.sqrt n := by
  sorry

theorem local_saddlepoint {d : ℕ} (marks : Fin d → ℕ) (hmarks : valid marks)
    (pole : Pole marks) :
    ∃ delta e A : ℝ, 0 < delta ∧ 0 < e ∧ 0 < A ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ c : Profile d,
      ‖(fun j => realProfile c j / n) - gradient (realRate pole) 0‖ ≤ delta →
      ∃ theta : Point d,
        (‖theta‖ < e ∧ gradient (realRate pole) theta = (fun j => realProfile c j / n)) ∧
        (∀ theta' : Point d, ‖theta'‖ < e →
          gradient (realRate pole) theta' = (fun j => realProfile c j / n) → theta' = theta) ∧
        0 < (hessian (realRate pole) theta).det ∧
        |mass marks n c / saddleValue pole n c theta - 1| ≤ A / n := by
  sorry

end CladeLaws
