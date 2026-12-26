import Mathlib

/-! Finite, exact models for the spectral partition proposal of Evans--Matsen.
    All statements concern actual products, covariance arrays, and rotations.
    No spectral or biological conclusion is included in a definition. -/
namespace SpectralPartitions
open scoped BigOperators

abbrev Point2 := ℝ × ℝ

def norm2 (x : Point2) : ℝ := x.1 ^ 2 + x.2 ^ 2
def dot2 (x y : Point2) : ℝ := x.1 * y.1 + x.2 * y.2
def cross2 (x y : Point2) : ℝ := x.1 * y.2 - x.2 * y.1
def frame (c s : ℝ) : Prop := 0 < c ^ 2 + s ^ 2
def turnProd (x : Point2) (c s : ℝ) : ℝ :=
  (c * x.1 + s * x.2) * (-s * x.1 + c * x.2)
def SameSign (a b : ℝ) : Prop :=
  (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)
def Generic (x y : Point2) (c s : ℝ) : Prop :=
  frame c s ∧ turnProd x c s ≠ 0 ∧ turnProd y c s ≠ 0
def GenericStable (x y : Point2) : Prop :=
  ∀ c s c' s', Generic x y c s → Generic x y c' s' →
    (SameSign (turnProd x c s) (turnProd y c s) ↔
     SameSign (turnProd x c' s') (turnProd y c' s'))
def tiltC (x : Point2) (t : ℝ) : ℝ := x.1 - t * x.2
def tiltS (x : Point2) (t : ℝ) : ℝ := x.2 + t * x.1

def gram {E K : Type*} [Fintype K] (B : E → K → ℝ) (e f : E) : ℝ :=
  ∑ k, B e k * B f k
def distanceSq {E K : Type*} [Fintype K] (B : E → K → ℝ) (e f : E) : ℝ :=
  ∑ k, (B e k - B f k) ^ 2
def kernelDistance {E : Type*} (P : E → E → ℝ) (e f : E) : ℝ :=
  P e e + P f f - 2 * P e f

def rotate {E K : Type*} [Fintype K] (B : E → K → ℝ)
    (R : K → K → ℝ) (e : E) (k : K) : ℝ := ∑ j, B e j * R j k
def OrthogonalRows {K : Type*} [Fintype K] [DecidableEq K]
    (R : K → K → ℝ) : Prop :=
  ∀ i j, ∑ k, R i k * R j k = if i = j then 1 else 0

-- Unit-edge four-arm star; columns are functions constant on each arm.
noncomputable def V : Fin 4 → Fin 3 → ℝ :=
  ![![1/2, 1/2, 1/2], ![1/2, -1/2, -1/2],
    ![-1/2, 1/2, -1/2], ![-1/2, -1/2, 1/2]]
noncomputable def W : Fin 4 → Fin 3 → ℝ :=
  ![![-1/10, 1/50, 43/50], ![7/10, 23/50, -11/50],
    ![-7/10, 17/50, -19/50], ![1/10, -41/50, -13/50]]
noncomputable def H (i j : Fin 4) : ℝ := (if i = j then 1 else 0) - 1/4

noncomputable def readProb (U : Fin 4 → Fin 3 → ℝ) (t : ℝ) (i j : Fin 4) : ℝ :=
  1/4 + (1/8) * ∑ k : Fin 3, U i k * (1 + (k.val : ℝ) * t) * U j k

noncomputable def readMean (P : Fin 4 → Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  (∑ i : Fin 4, P i j) / 4

noncomputable def covariance (P : Fin 4 → Fin 4 → ℝ) (e f : Fin 4) : ℝ :=
  (1/4) * ∑ i : Fin 4,
    (P i e - readMean P e) * (P i f - readMean P f)

noncomputable def eigenvalue (t : ℝ) (k : Fin 3) : ℝ := (1 + (k.val : ℝ) * t)^2 / 256

def rowProduct (U : Fin 4 → Fin 3 → ℝ) (i : Fin 4) : ℝ :=
  ∏ k : Fin 3, U i k

end SpectralPartitions
